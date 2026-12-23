/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SturmianPlacementMixed
import TDCSG.CriticalRadius.SturmianPlacementMenu

/-!
# Fixed-word placement and mixed-order controls

Run `lake env lean scripts/critical-radius/SturmianPlacement.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Suspension TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling

namespace SturmianPlacementChecks

-- The minimum really is attained, including at the switching phase.
example : ∃ (w : Bool → List Letter) (R : ℝ), IsAlgebraic ℚ R ∧
    (R : ℂ) ^ 2 ∈ cyclotomicField 5 ∧ (∃ z, Tracks 5 R w (bit alpha (1 - alpha)) z) ∧
    ∀ x r, 0 ≤ r → r < R → ¬ ∃ z, Tracks 5 r w (bit alpha x) z := by
  obtain ⟨h, w, hh, hw⟩ := spell_pair (n := 5) (by decide) alpha_mem_Ioo.1
    ((alpha_mem_iff (by decide)).mpr (by decide))
  obtain ⟨c, _, R, hR, hs, he, _, ht⟩ := minimum_tracks (by decide) alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh hw
  have hr : 0 ≤ R := by
    rw [← he]
    exact le_max_of_le_left (le_max_of_le_left (Continuation.wordCost_nonneg _ _ _))
  exact ⟨w, R, hR, hs, (ht _ _ hr).mp le_rfl, fun x r h lt hz ↦ lt.not_ge ((ht x r h).mpr hz)⟩

-- Half the golden slope uses a denominator, with zero literal totals on each disk.
example : ∃ (w : Bool → Word) (R : ℝ), (∀ b, turns (w b) = 0) ∧ IsAlgebraic ℚ R ∧
    (R : ℂ) ^ 2 ∈ cyclotomicField 15 ∧ ∀ x, ∃ z, MixedTracks 3 5 R w (bit (alpha / 2) x) z := by
  have hi : Irrational (alpha / 2) := by
    simpa using alpha_irrational.div_natCast (show (2 : ℕ) ≠ 0 by decide)
  have hm : ((alpha / 2 : ℝ) : ℂ) ∈ cyclotomicField (Nat.lcm 3 5) := by
    push_cast
    exact div_mem ((alpha_mem_iff (by decide)).mpr (by decide)) (by norm_num)
  have hp : 0 < alpha / 2 := by linarith [alpha_mem_Ioo.1]
  obtain ⟨h, w, hh, ht, hw⟩ := spell_mixed_pair (by decide) (by decide) hp hm
  obtain ⟨c, _, R, hR, hs, H, _⟩ :=
    minimum_mixedTracks (by decide) hi hp (by linarith [alpha_mem_Ioo.2]) hh hw
  exact ⟨w, R, ht, hR, hs, fun x ↦ ⟨_, H x⟩⟩

example (x : ℝ) : ∃ r w z, MixedTracks 3 5 r w (bit alpha x) z := by
  rw [mixedTracks_iff (by decide) (by decide) alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2,
    alpha_mem_iff (by decide)]
  decide

example (x : ℝ) : ¬ ∃ r w z, MixedTracks 3 4 r w (bit alpha x) z := by
  rw [mixedTracks_iff (by decide) (by decide) alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2,
    alpha_mem_iff (by decide)]
  decide

-- Identity on the plane does not remove the disk test. It fails at zero radius
-- at the origin and passes exactly on the boundary at radius one.
example : ∃ v : List Letter, (∀ z, globalWord 12 v z = z) ∧
    ¬ WordValid 12 0 v 0 0 ∧ WordValid 12 1 v 0 0 := by
  obtain ⟨v, he, hv⟩ := expand_mixed (m := 3) (n := 4) (by decide) [(false, 0)]
  refine ⟨v, fun z ↦ (he z).trans (rot_zero _ _), ?_, ?_⟩
  · exact fun H ↦ zero_lt_one.not_ge (show (1 : ℝ) ≤ 0 by
      simpa [Active, point, Physics.SpinMask.center, leftCenter] using (hv 0 0).mp H)
  · exact (hv 1 0).mpr (by simp [Active, point, Physics.SpinMask.center, leftCenter])

-- Some finite budget works, and every larger budget has its own exact minimum.
example : ∃ B : ℕ, ∀ L ≥ B, ∃ w : Bool → List Letter, (∀ b, (w b).length ≤ L) ∧
    ∃ R : ℝ, IsAlgebraic ℚ R ∧ (∀ x, ∃ z, Tracks 5 R w (bit alpha x) z) ∧
    ∀ x r, R ≤ r ↔ ∃ v : Bool → List Letter, (∀ b, (v b).length ≤ L) ∧
      ∃ z, Tracks 5 r v (bit alpha x) z := by
  obtain ⟨r, w, z, hz⟩ := (tracks_iff (n := 5) (by decide) alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2 0).mpr ((alpha_mem_iff (by decide)).mpr (by decide))
  refine ⟨max (w false).length (w true).length, fun L hL ↦ ?_⟩
  obtain ⟨v, hv, R, hR, _, H, H'⟩ := minimum_length_budget (n := 5) (by decide)
    alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 L
    ⟨0, r, w, fun b ↦ by cases b <;> omega, z, hz⟩
  exact ⟨v, hv, R, hR, H, H'⟩

-- No one finite budget suffices for all irrational slopes in the rotation field.
theorem budget_misses (L : ℕ) : ∃ a : ℝ, Irrational a ∧ 0 < a ∧ a < 1 ∧
    (a : ℂ) ∈ cyclotomicField 5 ∧
    ¬ ∃ x r, ∃ w : Bool → List Letter, (∀ b, (w b).length ≤ L) ∧
      ∃ z, Tracks 5 r w (bit a x) z := by
  let f (k : ℕ) := alpha / ↑(k + 1)
  have hi : Function.Injective f := by
    intro i j e
    have he := (div_eq_div_iff (by positivity : (↑(i + 1) : ℝ) ≠ 0)
      (by positivity : (↑(j + 1) : ℝ) ≠ 0)).mp e
    have h := mul_left_cancel₀ alpha_mem_Ioo.1.ne' he
    exact Nat.add_right_cancel (by exact_mod_cast h.symm : i + 1 = j + 1)
  by_contra h
  apply Set.infinite_range_of_injective hi
  apply (finite_menu_slopes (n := 5) (by decide) (finite_word_pairs L)).subset
  rintro _ ⟨k, rfl⟩
  have hir : Irrational (f k) := alpha_irrational.div_natCast (by omega)
  have hp : 0 < f k := div_pos alpha_mem_Ioo.1 (by positivity)
  have ho : f k < 1 := by
    apply (div_lt_iff₀ (by positivity : (↑(k + 1) : ℝ) > 0)).mpr
    push_cast
    linarith [alpha_mem_Ioo.2]
  have hm : (f k : ℂ) ∈ cyclotomicField 5 := by
    unfold f
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    exact div_mem ((alpha_mem_iff (by decide)).mpr (by decide)) (natCast_mem _ _)
  exact ⟨hir, hp, ho, Classical.byContradiction fun hn ↦ h ⟨_, hir, hp, ho, hm, hn⟩⟩

#print axioms finite_prefixTests
#print axioms wordCost_le_iff_prefixTests
#print axioms prefixTests_subset
#print axioms placement_offsets
#print axioms finite_placementTests
#print axioms placementTests_subset
#print axioms selectedCost_le_iff_placementTests
#print axioms minimum_selectedCost
#print axioms minimum_tracks
#print axioms unbounded_placement
#print axioms expand_mixed
#print axioms minimum_mixedTracks
#print axioms spell_mixed_pair
#print axioms mixedTracks_iff
#print axioms Tracks.nonneg
#print axioms minimum_menu
#print axioms finite_menu_slopes
#print axioms finite_word_pairs
#print axioms minimum_length_budget
#print axioms budget_misses

end SturmianPlacementChecks

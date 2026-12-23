/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.CriticalRadius.MixedChordMinimum

/-!
# Mixed-order mechanical chord checks

Run `lake env lean scripts/critical-radius/MixedChord.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Supercritical
open TDCSG.Suspension TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling
open TDCSG.CriticalRadius.Sturmian.MixedChord

namespace MixedChordChecks

-- The first point is the seam. The two distinct translation branches remain available there.
theorem seam_and_minimum_3_5 : ∃ (W : Finset Word) (r : ℝ) (c h : ℂ), h ≠ 0 ∧
    Record 3 5 r W alpha (1 - alpha) c h ∧
    (∃ u ∈ W, (∀ z, point 3 5 u z = z + alpha • h) ∧
      Active 3 5 r u (c + (1 - alpha) • h)) ∧
    (∃ u ∈ W, (∀ z, point 3 5 u z = z + (alpha - 1) • h) ∧
      Active 3 5 r u (c + (1 - alpha) • h)) ∧
    ∃ R : ℝ, IsAlgebraic ℚ R ∧ ∃ c₀ : ℂ, (∀ y, Record 3 5 R W alpha y c₀ h) ∧
      ∀ s y c', Record 3 5 s W alpha y c' h → R ≤ s := by
  classical
  obtain ⟨h, w, hh, _, hw⟩ := spell_mixed_pair (by decide) (by decide) alpha_mem_Ioo.1
    ((alpha_mem_iff (by decide)).mpr (by decide) : (alpha : ℂ) ∈ cyclotomicField (Nat.lcm 3 5))
  obtain ⟨c, _, R, _, _, H, _⟩ := minimum_mixedTracks (by decide) alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh hw
  have H' : Record 3 5 R {w false, w true} alpha (1 - alpha) c h := by
    intro i
    refine ⟨w (bit alpha (1 - alpha) i), ?_, (H _).1 i, ((H _).2.1 i).symm⟩
    cases bit alpha (1 - alpha) i <;> simp
  have hc := H'.covers alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh
  exact ⟨_, R, c, h, hh, H', hc.1 _ ⟨by linarith [alpha_mem_Ioo.2], le_rfl⟩,
    hc.2 _ ⟨le_rfl, by linarith [alpha_mem_Ioo.1]⟩,
    H'.minimum (by decide) alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh⟩

-- At a rim contact a rotation agrees with translation at one input.
-- The same signed block cannot be treated as a globally translating spelling.
theorem rotational_rim_coincidence : ∃ d : ℂ, d ≠ 0 ∧
    Active 3 5 1 [(false, 1)] 0 ∧ point 3 5 [(false, 1)] 0 = 0 + d ∧
    ¬ ∀ z, point 3 5 [(false, 1)] z = z + d := by
  let d := point 3 5 [(false, 1)] 0
  have hω : root 3 ≠ 1 :=
    (isPrimitiveRoot_factor (n := 3) (by decide)).ne_one (by decide)
  have hd : d ≠ 0 := by
    intro hd
    have he : -1 + root 3 = 0 := by
      simpa [d, point, rot, order, Physics.SpinMask.center, leftCenter] using hd
    exact hω (by linear_combination he)
  refine ⟨d, hd, by simp [Active, point, Physics.SpinMask.center, leftCenter], by simp [d], ?_⟩
  intro h
  apply hd
  simpa [point, rot] using (h (Physics.SpinMask.center false)).symm

-- The order-seven conclusion concerns the number of signed blocks, even for unbounded exponents.
theorem seven_block_budget {a x : ℝ} {c h : ℂ} (ht : ¬ IsAlgebraic ℚ (criticalRadius 7))
    (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0) (L : ℕ) :
    ∃ i : ℕ, ∀ w : Word, Active 7 7 (criticalRadius 7) w (c + site h a x i) →
      point 7 7 w (c + site h a x i) = c + site h a x (i + 1) → L < w.length :=
  exists_visit_of_transcendental_criticalRadius_seven ht ha hp ho hh L

theorem firstRadius_algebraic_7_14 {a x : ℝ} {c h : ℂ} {W : Finset Word}
    (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0)
    (H : Record 7 14 (firstRadius 7 14) W a x c h) : IsAlgebraic ℚ (firstRadius 7 14) :=
  H.isAlgebraic_firstRadius (admissible_of_seven_le (by decide) (by decide)) ha hp ho hh

#print axioms translates_of_two_points
#print axioms isClosed_covers
#print axioms Record.covers
#print axioms Covers.record
#print axioms Covers.eventually_descent
#print axioms Record.infinite_orbit
#print axioms Record.isAlgebraic_firstRadius
#print axioms exists_record_of_length_bound
#print axioms exists_visit_of_transcendental_firstRadius
#print axioms exists_visit_of_transcendental_criticalRadius_seven
#print axioms Record.minimum

end MixedChordChecks

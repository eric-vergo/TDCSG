/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ThinWallBasic
public import TDCSG.Tensor.CensoredSweep
import TDCSG.CriticalRadius.ChordReach
import TDCSG.CriticalRadius.LineDegree
import all TDCSG.CriticalRadius.ShiftLines
import all TDCSG.Family.FiniteTests
import Mathlib.Data.Set.Card.Arithmetic

/-! # One-erasure capacity of components surviving a forbidden set -/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace TDCSG.ThinWall

variable {n m k : ℕ} {r : ℝ} {D F : Set ℂ} {x y : ℂ}

local instance : Fintype Letter :=
  ⟨{.a, .aInv, .b, .bInv}, fun l ↦ by cases l <;> simp⟩

/-- Delete trailing idle steps. The last moving step has a safe predecessor. -/
theorem exists_last_step (hy : y ∈ component n r D x) (hne : y ≠ x) :
    ∃ (l : Letter) (z : ℂ), z ∈ component n r D x ∧ z ≠ y ∧
      l.perm n r z = y ∧ l.glob n z = y := by
  obtain ⟨w, hw, rfl⟩ := hy
  induction w using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton w l ih =>
    have hs : Safe n r D x w := fun u hu ↦ hw u (hu.trans (List.prefix_append ..))
    rw [applyWord_append] at hne ⊢
    let z := applyWord n r w x
    by_cases he : l.perm n r z = z
    · change l.perm n r z ≠ x at hne
      rw [he] at hne
      simpa only [applyWord, show l.perm n r (applyWord n r w x) = _ from he] using ih hs hne
    have hz : z ∈ Metric.closedBall l.center r :=
      by_contra fun h ↦ he (Family.letter_perm_apply_of_notMem h)
    exact ⟨l, z, ⟨w, hs, rfl⟩, Ne.symm he, rfl, (Letter.perm_apply_of_mem hz).symm⟩

private theorem factor_nonreal (hn : 3 ≤ n) (l : Letter) : (l.factor n).im ≠ 0 := by
  have ha := im_factor_a_ne_zero hn
  have hi : (Letter.factor n .aInv).im ≠ 0 := by
    intro h
    apply ha
    rw [Letter.factor, Complex.exp_neg, Complex.inv_im]
    rw [show (Complex.exp _).im = 0 from h, neg_zero, zero_div]
  cases l
  · exact ha
  · exact hi
  · exact ha
  · exact hi

/-- A signed turn takes at most one point of a given line back into that line. -/
theorem line_step_subsingleton (hn : 3 ≤ n) (l : Letter) (L : ℂ × ℂ) :
    {z ∈ realAffineLine L | l.glob n z ∈ realAffineLine L}.Subsingleton := by
  rintro z ⟨hz, hgz⟩ w ⟨hw, hgw⟩
  by_contra hne
  have hd : L.2 ≠ 0 := by
    intro h
    simp [realAffineLine, h] at hz hw
    exact hne (hz.trans hw.symm)
  have hu : l.factor n ≠ 0 := norm_ne_zero_iff.mp (by rw [Letter.norm_factor]; simp)
  have he (a : ℂ) : l.glob n a = l.factor n * a + l.glob n 0 := by
    unfold Letter.glob
    ring
  rw [he] at hgz hgw
  obtain ⟨t, ht⟩ := exists_parallel_of_two_frame_points hu hne hz hw hgz hgw
  have ht' : (t : ℂ) * l.factor n = 1 := mul_right_cancel₀ hd (by
    rw [mul_assoc, one_mul]; exact ht.symm)
  have hi := congrArg Complex.im ht'
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.one_im] at hi
  have ht0 := (mul_eq_zero.mp hi).resolve_right (factor_nonreal hn l)
  simp [ht0] at ht'

/-- Count the anchor, the sites off the line, and the possible arrivals on the line
from each side of the partition for each of the four letters. -/
theorem component_encard_le (hn : 3 ≤ n) (L : ℂ × ℂ) :
    (component n r D x).encard ≤ 5 * (component n r D x \ realAffineLine L).encard + 5 := by
  let U := component n r D x \ realAffineLine L
  let T (l : Letter) := l.glob n '' (U ∪ {z ∈ realAffineLine L | l.glob n z ∈ realAffineLine L})
  have hT (l : Letter) : (T l).encard ≤ U.encard + 1 :=
    (encard_image_le ..).trans ((encard_union_le ..).trans
      (add_le_add le_rfl (encard_le_one_iff_subsingleton.mpr (line_step_subsingleton hn l L))))
  have hs : component n r D x ⊆ insert x (U ∪ ⋃ l, T l) := by
    intro y hy
    by_cases he : y = x
    · exact .inl he
    by_cases h : y ∈ realAffineLine L
    · obtain ⟨l, z, hz, _, _, rfl⟩ := exists_last_step hy he
      refine .inr (.inr (mem_iUnion.mpr ⟨l, z, ?_, rfl⟩))
      by_cases hm : z ∈ realAffineLine L
      · exact .inr ⟨hm, h⟩
      · exact .inl ⟨hz, hm⟩
    exact .inr (.inl ⟨hy, h⟩)
  have hsum : (⋃ l, T l).encard ≤ 4 * (U.encard + 1) := by
    refine (encard_iUnion_le_of_fintype T).trans ?_
    have hc : Fintype.card Letter = 4 := by decide
    simpa only [Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat] using
      Finset.sum_le_card_nsmul Finset.univ (fun l ↦ (T l).encard) _ (fun l _ ↦ hT l)
  calc
    _ ≤ (U ∪ ⋃ l, T l).encard + 1 := (encard_mono hs).trans (encard_insert_le ..)
    _ ≤ U.encard + 4 * (U.encard + 1) + 1 :=
      add_le_add ((encard_union_le ..).trans (add_le_add le_rfl hsum)) le_rfl
    _ = 5 * U.encard + 5 := by ring

/-- An infinite surviving component supports arbitrarily large exact codes for one
disclosed erasure. This concerns the entire component at one fixed anchor. -/
theorem component_infinite_iff_unlimited (hn : 3 ≤ n) :
    (component n r D x).Infinite ↔ Unlimited (component n r D x) := by
  refine ⟨fun hi ↦ unlimited_iff_offLine.mpr fun L hf ↦ hi ?_, Unlimited.infinite⟩
  have h := component_encard_le (r := r) (D := D) (x := x) hn L
  rw [← hf.cast_ncard_eq] at h
  exact finite_of_encard_le_coe (k := 5 * _ + 5) (by push_cast; exact h)

theorem component_fits_iff (hn : 3 ≤ n) (hi : (component n r D x).Infinite) (hk : 2 ≤ k) :
    Fits (component n r D x) m k ↔ 2 * k ≤ m :=
  ((component_infinite_iff_unlimited hn).mp hi).fits_iff hk

/-- Equality of the two censor tests on a prescribed orbit, with no regularity
assumption on the forbidden set. -/
theorem finite_components_iff (hn : 3 ≤ n) :
    (∀ a ∈ orbit n n r r x, (component n r D a).Finite) ↔
      ∀ a ∈ orbit n n r r x, ¬ Unlimited (component n r D a) := by
  simp only [← component_infinite_iff_unlimited hn, Set.Infinite, not_not]

private theorem component_prepend {l : Letter} (hx : x ∉ D)
    (hy : y ∈ component n r D (l.perm n r x)) : y ∈ component n r D x := by
  obtain ⟨w, hw, rfl⟩ := hy
  refine ⟨l :: w, ?_, rfl⟩
  rintro (_ | ⟨j, u⟩) hu
  · exact hx
  · obtain ⟨rfl, hv⟩ := List.cons_prefix_cons.mp hu
    exact hw u hv

/-- Restart after the final visit to a newly forbidden point, if any. -/
private theorem restart {w : List Letter} (hw : Safe n r D x w)
    (hy : applyWord n r w x ∉ F) :
    ∃ a ∈ component n r D x, (a = x ∨ ∃ l : Letter, ∃ z ∈ F, l.perm n r z = a) ∧
      applyWord n r w x ∈ component n r (D ∪ F) a := by
  induction w generalizing x with
  | nil =>
    exact ⟨x, mem_component_self.mpr hw.start, .inl rfl,
      mem_component_self.mpr (not_or.mpr ⟨hw.start, hy⟩)⟩
  | cons l w ih =>
    obtain ⟨a, ha, he, hs⟩ := ih hw.tail hy
    have hax := component_prepend hw.start ha
    rcases he with rfl | h
    · by_cases hx : x ∈ F
      · exact ⟨_, hax, .inr ⟨l, x, hx, rfl⟩, hs⟩
      · exact ⟨x, mem_component_self.mpr hw.start, .inl rfl,
          component_prepend (not_or.mpr ⟨hw.start, hx⟩) hs⟩
    · exact ⟨a, hax, .inr h, hs⟩

/-- After any finite further deletion, one old or newly exposed anchor still
supports unbounded dimension. The new anchor is chosen once for all widths. -/
theorem exists_unlimited_after_finite (hn : 3 ≤ n) (hi : (component n r D x).Infinite)
    (hf : F.Finite) :
    ∃ a ∈ component n r D x, (a = x ∨ ∃ l : Letter, ∃ z ∈ F, l.perm n r z = a) ∧
      Unlimited (component n r (D ∪ F) a) := by
  let A := component n r D x ∩
    insert x (image2 (fun l : Letter ↦ l.perm n r) univ F)
  have ha : A.Finite := ((finite_univ.image2 _ hf).insert x).subset inter_subset_right
  by_contra! h
  have hc (a) (ha : a ∈ A) : (component n r (D ∪ F) a).Finite := by
    by_contra hi'
    apply h a ha.1 _ ((component_infinite_iff_unlimited hn).mp hi')
    rcases ha.2 with he | ⟨l, _, z, hz, he⟩
    · exact .inl he
    · exact .inr ⟨l, z, hz, he⟩
  apply hi.sdiff hf
  refine (ha.biUnion hc).subset ?_
  rintro y ⟨⟨w, hw, rfl⟩, hy⟩
  obtain ⟨a, ham, he, hs⟩ := restart hw hy
  refine mem_iUnion₂.mpr ⟨a, ⟨ham, ?_⟩, hs⟩
  rcases he with he | ⟨l, z, hz, he⟩
  · exact .inl he
  · exact .inr ⟨l, mem_univ _, z, hz, he⟩

theorem component_empty : component n r ∅ x = orbit n n r r x := by
  refine Subset.antisymm (component_subset.trans sdiff_subset) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨w, hw⟩ := exists_applyWord_eq hg
  exact ⟨w, fun _ _ ↦ notMem_empty _, hw _⟩

/-- No finite censor can suppress all unbounded capacity in an infinite orbit. -/
theorem exists_unlimited_of_finite (hn : 3 ≤ n) (hi : (orbit n n r r x).Infinite)
    (hf : F.Finite) :
    ∃ a ∈ orbit n n r r x, (a = x ∨ ∃ l : Letter, ∃ z ∈ F, l.perm n r z = a) ∧
      Unlimited (component n r F a) := by
  rw [← component_empty] at hi
  simpa only [component_empty, empty_union] using exists_unlimited_after_finite hn hi hf

end TDCSG.ThinWall

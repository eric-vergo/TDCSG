/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream tests for orbital one-erasure capacity -/

open Set TDCSG TDCSG.Supercritical TDCSG.Tiling
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open scoped Real goldenRatio

namespace CapacitySynthesisChecks

variable {r : ℝ}

/-- The width bound really needs a nontrivial message. -/
theorem singleton : Fits univ 1 1 := by
  obtain ⟨_, ht⟩ := FiniteSwitch.movable_menu (m := 1) (by decide) (by decide)
    (FiniteSwitch.twice 1) (fun _ ↦ false)
  obtain ⟨V, hc, hs, hr⟩ := PatternCapacity.trivial_code (m := 1) (by decide)
  refine ⟨_, ht.at_center.1, fun _ ↦ mem_univ _, V, hc, ?_, fun _ ↦ hr _⟩
  intro i w hi
  obtain ⟨j, rfl⟩ := hs i w hi
  exact (ht.at_center.2 _).mpr ⟨j, (FiniteSwitch.twice_walk j).symm⟩

open FiniteSwitch in
theorem finite_jump : Fits (orbit 5 5 radius radius 0) 16 8 ∧
    ¬ Carries (orbit 5 5 radius radius 0) 9 ∧
    ¬ Bank (orbit 5 5 radius radius 0) 17 ∧
    ∀ s < radius, ¬ Carries (orbit 5 5 s s 0) 2 := by
  refine ⟨(zero_minimal_iff (k := 8) (by decide) (by decide)).mpr le_rfl,
    mt (zero_at_iff (k := 9) (by decide)).mp (by decide), ?_,
    fun s hs ↦ mt (zero_iff (k := 2) (by decide) (by decide)).mp hs.not_ge⟩
  rintro ⟨p, hp, ht⟩
  exact (by decide : ¬17 ≤ 16) ((movable_all_walks_iff (by decide)).mp
    fun e v ↦ ⟨_, fun _ ↦ hp _, ht e v⟩)

/-- A fixed seed attains the unlimited threshold. -/
theorem five_zero : Unlimited (orbit 5 5 r r 0) ↔ √(3 + φ) ≤ r := by
  rw [unlimited_iff]
  exact ⟨fun h ↦ le_of_not_gt fun hl ↦
    not_finite_iff_infinite.mpr (infinite_GG_of_infinite_orbit h)
      ((CriticalRadius.finite_GG_five_iff r).mpr hl),
    CriticalRadius.infinite_orbit_zero_five⟩

theorem mixed_thresholds :
    firstRadius 2 5 = 2 * √(3 + φ) ∧ firstRadius 5 2 = 2 * √(3 + φ) := by
  simpa only [firstRadius_eq_criticalRadius, CriticalRadius.criticalRadius_five] using
    first_halfTurn five_admissible

/-- A half turn preserves the gap between one successful seed and all seeds. -/
theorem mixed_coexistence (hr : 2 * √(3 + φ) ≤ r) :
    Unlimited (orbit 2 5 r r (-1)) ∧ ¬ Everywhere 2 5 r (closedUnion r) := by
  have hl : 1 < √(3 + φ) := by
    simpa only [firstRadius_eq_criticalRadius, CriticalRadius.criticalRadius_five] using
      one_lt_firstRadius five_admissible
  have hp : (0 : ℂ) ∈ overlap (r / 2) := by
    simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter] using
      (show 1 ≤ r / 2 by linarith)
  have h := (left_halfTurn_iff hp (h := r) (by linarith) (by nlinarith)).mpr
    (CriticalRadius.infinite_orbit_zero_five (by linarith))
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_zero, zero_sub] at h
  exact ⟨unlimited_iff.mpr h, not_everywhere_halfTurn (by linarith) (.inl rfl)
    (openUnion_subset_closedUnion _)⟩

/-- Projection still bounds the mixed group when the half-turn disk grows. -/
theorem bounded_mixed (hr : r < √(3 + φ)) (h : ℝ) :
    Finite (GG 2 5 h (2 * r)) := by
  by_contra hn
  exact not_finite_iff_infinite.mpr (halfTurn_lower (.inl (not_finite_iff_infinite.mp hn)))
    ((CriticalRadius.finite_GG_five_iff r).mpr hr)

theorem ten_gap (hl : √(34 - 14 * √5) ≤ r) (hu : r < 2) :
    Everywhere 10 10 r (overlap r) ∧ ¬ Everywhere 10 10 r (openUnion r) := by
  have ht : Supercritical.Admissible 10 10 := by unfold Supercritical.Admissible; decide
  rw [overlap_iff ht, union_iff ht (.inr rfl), overlapSuperRadius_ten, superRadius_ten]
  exact ⟨hl, hu.not_ge⟩

theorem no_crystal :
    ¬ (∀ N : ℕ, ∃ k ≥ N, ∃ x, Carries (orbit 3 6 r r x) k) := by
  rw [varying_iff_group, infinite_group_iff (by decide) (by decide)]
  exact fun h ↦ h.1 (by decide)

open MeasureTheory CriticalRadius.OrbitDimension in
/-- One seed supplies each finite bank on a finite orbit. There is no single
subcritical radius at which all the widths are available. -/
theorem below_five :
    ∃ x, Below 5 5 (firstRadius 5 5) x ∧
      ∀ r < firstRadius 5 5, ¬ Unlimited (orbit 5 5 r r x) := by
  have h := first_measure (a := 5) (b := 5) (by decide) (by decide) (by decide)
    (fun _ : Empty ↦ (0 : ℂ)) (fun _ ↦ 0)
  have hp : 0 < ENNReal.ofReal (1 / (2 * (Nat.lcm 5 5 : ℝ))) := by norm_num
  obtain ⟨x, ⟨hx, _⟩, _⟩ := nonempty_of_measure_ne_zero (hp.trans_le h).ne'
  refine ⟨x, hx, fun r hr hi ↦ hr.not_ge ?_⟩
  exact ((infinite_group_iff (by decide : 2 ≤ 5) (by decide : 2 ≤ 5)).mp
    (infinite_GG_of_infinite_orbit hi.infinite)).2

end CapacitySynthesisChecks

#print axioms Encodes.width
#print axioms plane_iff
#print axioms zero_at_iff
#print axioms zero_iff
#print axioms banks_iff
#print axioms fits_iff
#print axioms unlimited_iff
#print axioms varying_iff_group
#print axioms common_iff
#print axioms halfTurn_groups
#print axioms first_halfTurn
#print axioms first_measure
#print axioms CapacitySynthesisChecks.mixed_coexistence
#print axioms CapacitySynthesisChecks.below_five

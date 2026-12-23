/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Public checks for the closed half-turn window -/

set_option autoImplicit false

open Complex Set TDCSG TDCSG.Supercritical
open TDCSG.CriticalRadius.HalfWindow
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open scoped Real goldenRatio

namespace TDCSG.CriticalRadius.HalfWindow.Checks

example (u : ℂ) (hu : u ≠ 0) : halfReturn 1 u ≠ u := by
  rw [halfReturn, spin_one]
  intro h
  apply hu
  linear_combination -(1 / 2) * h

/-- At five the second power really does return from rim to rim. -/
theorem five_tangent :
    let a := factor 5 ^ 2
    let h := 2 * Real.sin (2 * π / 5)
    ∃ u : ℂ, ‖u‖ = h ∧ ‖halfReturn a u‖ = h ∧ halfReturn a u = 1 - a := by
  dsimp
  let a := factor 5 ^ 2
  have ha : ‖a‖ = 1 := by simp [a, norm_pow, norm_factor]
  have ha₀ : a ≠ 0 := pow_ne_zero _ (factor_ne_zero _)
  have hh : ‖1 - a‖ = 2 * Real.sin (2 * π / 5) := by
    change ‖1 - factor 5 ^ 2‖ = _
    rw [chord_eq_sin (by decide) (by decide : 2 ≤ 5)]
    norm_num [mul_comm]
  have he : spin a (1 - a⁻¹) = 1 - a := by
    unfold spin
    linear_combination -mul_inv_cancel₀ ha₀
  refine ⟨-(1 - a⁻¹), ?_, ?_, ?_⟩
  · rw [norm_neg, norm_one_sub_inv ha, hh]
  · rw [halfReturn, neg_neg, he, hh]
  · rw [halfReturn, neg_neg, he]

example (r : ℝ) (p : ℂ) :
    (orbit 2 5 (2 * Real.sin (2 * π / 5)) r p).encard ≤ 4005 := by
  simpa using HalfWindow.encard_orbit_le (n := 5) (by decide) le_rfl r p

/-- Optimizing the independent right radius recovers the numerical common threshold,
while decreasing the half-turn radius can make every right radius finite. -/
theorem independent_right {n : ℕ} (hn : 5 ≤ n) (hd : Admissible n n) :
    let F := firstRadius n n
    firstRadius 2 n = 2 * F ∧
      (∀ r : ℝ, (∃ h : ℝ, Infinite (GG 2 n h r)) ↔ 2 * F ≤ r) ∧
      ∃ H > 2 * Real.sin (2 * π / n), H < 2 * F ∧
        (∀ h ≤ H, ∀ r : ℝ, Finite (GG 2 n h r)) ∧ Infinite (GG 2 n (2 * F) (2 * F)) := by
  dsimp
  let F := firstRadius n n
  have hF := one_lt_firstRadius hd
  have hInf : Infinite (GG n n F F) := hasInfinite_closedUnion_iff.mp (hasInfinite_firstRadius hd)
  have hw : Infinite (GG 2 n (2 * F) (2 * F)) :=
    (halfTurn_groups n (h := 2 * F) (s := F) (by positivity) (by nlinarith)).1.mpr hInf
  refine ⟨(first_halfTurn hd).1, ?_, ?_⟩
  · intro r
    constructor
    · rintro ⟨h, hr⟩
      have he : 2 * (r / 2) = r := by ring
      rw [← he] at hr
      have hv : Infinite (GG n n (r / 2) (r / 2)) := halfTurn_lower (Or.inl hr)
      have hle := (hasInfinite_iff_firstRadius_le hd).mp (hasInfinite_closedUnion_iff.mpr hv)
      linarith
    · intro hr
      refine ⟨2 * F, not_finite_iff_infinite.mp fun hf ↦ ?_⟩
      exact (not_finite_iff_infinite.mpr hw) (finite_GG_of_le 2 n le_rfl hr hf)
  · obtain ⟨H, hH, hf⟩ := HalfWindow.exists_gt_finite hn
    refine ⟨H, hH, ?_, hf, hw⟩
    by_contra! h
    exact (not_finite_iff_infinite.mpr hw) (hf _ h _)

/-- The fivefold group changes from finite to infinite while the right disk stays fixed
at the independent minimum. A strictly smaller half-turn radius than the right radius
already suffices for infinitude. -/
theorem five_slice :
    let F := √(3 + φ)
    let H := 2 * √(2 + φ)
    (∀ p : ℂ, (orbit 2 5 (2 * Real.sin (2 * π / 5)) (2 * F) p).encard ≤ 4005) ∧
      2 * Real.sin (2 * π / 5) < H ∧ H < 2 * F ∧
      (orbit 2 5 H (2 * F) (-1)).Infinite := by
  dsimp
  let F := √(3 + φ)
  let H := 2 * √(2 + φ)
  have hφ := Real.goldenRatio_pos
  have hF : F ^ 2 = 3 + φ := Real.sq_sqrt (by positivity)
  have hH : H ^ 2 = 4 * (2 + φ) := by
    change (2 * √(2 + φ)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hH₀ : 0 ≤ H := by positivity
  have hF₀ : 0 ≤ F := by positivity
  have hH₁ : 2 < H := by nlinarith
  have hHF : H < 2 * F := by nlinarith
  have hcover : 4 * F ^ 2 ≤ H ^ 2 + 4 := by linarith
  have hfirst : firstRadius 5 5 = F :=
    (firstRadius_eq_criticalRadius 5).trans CriticalRadius.criticalRadius_five
  have hF₁ : 1 < F := hfirst ▸ one_lt_firstRadius five_admissible
  have h0 : (0 : ℂ) ∈ overlap F := by
    simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter] using hF₁.le
  have hi : (orbit 5 5 F F 0).Infinite := CriticalRadius.infinite_orbit_zero_five le_rfl
  refine ⟨fun p ↦ ?_, ?_, hHF, ?_⟩
  · simpa using HalfWindow.encard_orbit_le (n := 5) (by decide) le_rfl (2 * F) p
  · linarith [Real.sin_le_one (2 * π / 5)]
  · simpa using (left_halfTurn_iff h0 hH₀ hcover).mpr hi

#print axioms HalfWindow.encard_orbit_le_of_chords
#print axioms HalfWindow.encard_orbit_le
#print axioms HalfWindow.finite_of_chords
#print axioms HalfWindow.finite
#print axioms HalfWindow.exists_gt_finite_of_finite
#print axioms HalfWindow.exists_gt_finite
#print axioms five_tangent
#print axioms independent_right
#print axioms five_slice

end TDCSG.CriticalRadius.HalfWindow.Checks

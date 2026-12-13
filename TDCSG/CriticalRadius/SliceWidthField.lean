/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SliceRelation
public import Mathlib.FieldTheory.AlgebraicClosure
import TDCSG.CriticalRadius.HeightField
import TDCSG.CriticalRadius.LinearRadicals

/-!
# Field membership and algebraicity of critical slice widths

An infinite critical parallel slice walk has a boundary height in either transverse
direction whose positive half-width lies in any field containing the real algebraic
numbers and the relevant squared widths. An algebraic squared width at any algebraic
translate of a slice height forces the critical radius to be algebraic.
-/

public section

open Complex Filter IntermediateField Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ}
  (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)

include hn hV hinf hcenter hactive hstep hf

/-- In any transverse direction there is a boundary height with positive half-width in a given
field containing the real algebraic numbers and all positive squared boundary widths. -/
theorem exists_boundary_slice_width_mem (F : IntermediateField ℚ ℝ)
    (hF : ∀ x, IsAlgebraic ℚ x → x ∈ F)
    (hF_sq : ∀ z ∈ boundarySliceHeights (criticalRadius n) p V a,
      z ^ 2 < criticalRadius n ^ 2 → criticalRadius n ^ 2 - z ^ 2 ∈ F)
    (σ : ℝ) :
    ∃ z ∈ boundarySliceHeights (criticalRadius n) p V a, z ^ 2 < criticalRadius n ^ 2 ∧
      √(criticalRadius n ^ 2 - z ^ 2) ∈ F ∧ 0 ≤ σ * z := by
  let T := {z ∈ boundarySliceHeights (criticalRadius n) p V a | z ^ 2 < criticalRadius n ^ 2}
  let b (z : ℝ) := √(criticalRadius n ^ 2 - z ^ 2)
  have hT : T.Finite := hf.subset fun z hz ↦
    (boundarySliceHeights_subset_recurrentSliceHeights hz.1).exists
  have hsq : ∀ w ∈ b '' T, 0 ≤ w ∧ w ^ 2 ∈ F := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [show b z ^ 2 = criticalRadius n ^ 2 - z ^ 2 from Real.sq_sqrt (sub_nonneg.mpr hz.2.le)]
    exact hF_sq z hz.1 hz.2
  obtain ⟨D, hD₀, hD⟩ := TDCSG.exists_negative_radical_velocity F (b '' T) (hT.image b) hsq
  have hD' (z : ℝ) (hz : z ∈ boundarySliceHeights (criticalRadius n) p V a)
      (hzsq : z ^ 2 < criticalRadius n ^ 2) : D (b z) ≤ 0 := by
    by_cases hzF : b z ∈ F
    · exact (hD₀ _ hzF).le
    · exact (hD _ ⟨z, ⟨hz, hzsq⟩, rfl⟩ hzF).le
  obtain ⟨z, hz, hzsq, hzero, hσ⟩ :=
    exists_boundary_slice_of_weakInward hn hV hinf hcenter hactive hstep hf D
      (fun x hx ↦ hD₀ x (hF x hx)) hD' σ
  refine ⟨z, hz, hzsq, ?_, hσ⟩
  by_contra hzF
  exact (hD (b z) ⟨z, ⟨hz, hzsq⟩, rfl⟩ hzF).ne hzero

/-- If the critical radius is transcendental, every algebraic translate of a slice height
is transcendental. -/
theorem transcendental_of_isAlgebraic_sub_slice_height (j : ℕ) {y : ℝ}
    (hy : IsAlgebraic ℚ (y - ((a j - p) / V).im))
    (hr : Transcendental ℚ (criticalRadius n)) : Transcendental ℚ y := by
  intro hy'
  apply hr ((isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height
    hn hV hinf hcenter hactive hstep hf j).mpr ?_)
  simpa only [sub_sub_cancel] using hy'.sub hy

/-- At a transcendental critical radius, either strict sign of the height is attainable
by a positive boundary half-width in the field. -/
theorem exists_boundary_slice_width_mem_of_transcendental (F : IntermediateField ℚ ℝ)
    (hF : ∀ x, IsAlgebraic ℚ x → x ∈ F)
    (hF_sq : ∀ z ∈ boundarySliceHeights (criticalRadius n) p V a,
      z ^ 2 < criticalRadius n ^ 2 → criticalRadius n ^ 2 - z ^ 2 ∈ F)
    (hr : Transcendental ℚ (criticalRadius n)) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ z ∈ boundarySliceHeights (criticalRadius n) p V a, z ^ 2 < criticalRadius n ^ 2 ∧
      √(criticalRadius n ^ 2 - z ^ 2) ∈ F ∧ 0 < σ * z := by
  obtain ⟨z, hz, hzsq, hzF, hsign⟩ :=
    exists_boundary_slice_width_mem hn hV hinf hcenter hactive hstep hf F hF hF_sq σ
  obtain ⟨i, hi⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hz).exists
  have hztr : Transcendental ℚ z := by
    rw [← hi]
    exact fun hi' ↦ hr ((isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height
      hn hV hinf hcenter hactive hstep hf i).mpr hi')
  have hz₀ : z ≠ 0 := fun hz₀ ↦ hztr (hz₀ ▸ isAlgebraic_zero)
  exact ⟨z, hz, hzsq, hzF, lt_of_le_of_ne hsign (mul_ne_zero hσ hz₀).symm⟩

/-- An algebraic squared width at any algebraic translate of a slice height forces
the critical radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_isAlgebraic_sq_sub_slice_height (j : ℕ) {y : ℝ}
    (hy : IsAlgebraic ℚ (y - ((a j - p) / V).im))
    (hsq : IsAlgebraic ℚ (criticalRadius n ^ 2 - y ^ 2)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  have hytr := transcendental_of_isAlgebraic_sub_slice_height hn hV hinf hcenter hactive hstep
    hf j hy hr
  have hy₀ : y ≠ 0 := fun hy₀ ↦ hytr (hy₀ ▸ isAlgebraic_zero)
  let K := algebraicClosure ℚ ℝ
  let F := (K⟮y⟯).restrictScalars ℚ
  have hF (x : ℝ) (hx : IsAlgebraic ℚ x) : x ∈ F :=
    (K⟮y⟯).algebraMap_mem (⟨x, mem_algebraicClosure_iff.mpr hx⟩ : K)
  have hdiff (z : ℝ) (hz : z ∈ boundarySliceHeights (criticalRadius n) p V a) :
      IsAlgebraic ℚ (z - y) := by
    obtain ⟨i, hi⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hz).exists
    have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
    have hij := isAlgebraic_sub_slice_heights (p := p) hn hVa hcenter hstep i j
    simpa only [hi, sub_sub_sub_cancel_right] using hij.sub hy
  have hF_sq (z : ℝ) (hz : z ∈ boundarySliceHeights (criticalRadius n) p V a) :
      criticalRadius n ^ 2 - z ^ 2 ∈ F :=
    TDCSG.sq_sub_sq_mem_adjoin_of_isAlgebraic_sq_sub hsq (hdiff z hz)
  obtain ⟨z, hz, hzsq, hzF, hsign⟩ := exists_boundary_slice_width_mem_of_transcendental
    hn hV hinf hcenter hactive hstep hf F hF (fun z hz _ ↦ hF_sq z hz) hr (neg_ne_zero.mpr hy₀)
  have hzy : z ≠ y := by
    intro h
    rw [h] at hsign
    exact hsign.not_ge (by rw [neg_mul, ← pow_two]; exact neg_nonpos.mpr (sq_nonneg y))
  exact TDCSG.sqrt_sq_sub_sq_not_mem_adjoin_of_isAlgebraic_sq_sub hytr hsq (hdiff z hz)
    hzy hzsq.le hzF

/-- The critical radius is algebraic exactly when the half-width at a given slice height
of an infinite critical parallel slice walk is algebraic. -/
theorem isAlgebraic_criticalRadius_iff_isAlgebraic_slice_halfWidth (j : ℕ) :
    IsAlgebraic ℚ (criticalRadius n) ↔
      IsAlgebraic ℚ (√(criticalRadius n ^ 2 - ((a j - p) / V).im ^ 2)) := by
  let y := ((a j - p) / V).im
  have habs : |y| ≤ criticalRadius n := by
    calc
      |y| ≤ ‖(a j - p) / V‖ := abs_im_le_norm _
      _ = dist p (a j) := by rw [norm_div, hV, div_one, dist_comm, dist_eq_norm]
      _ ≤ criticalRadius n := hactive j
  have hy : y ^ 2 ≤ criticalRadius n ^ 2 := sq_le_sq.mpr (habs.trans (le_abs_self _))
  have heq := Real.sq_sqrt (sub_nonneg.mpr hy)
  constructor
  · intro hr
    have hj := (isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height
      hn hV hinf hcenter hactive hstep hf j).mp hr
    exact IsAlgebraic.of_pow (by decide : 0 < (2 : ℕ)) (heq.symm ▸ (hr.pow 2).sub (hj.pow 2))
  · intro hb
    apply isAlgebraic_criticalRadius_of_isAlgebraic_sq_sub_slice_height
      hn hV hinf hcenter hactive hstep hf j (y := y)
    · simpa only [y, sub_self] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℝ))
    · exact heq ▸ hb.pow 2

end TDCSG.CriticalRadius

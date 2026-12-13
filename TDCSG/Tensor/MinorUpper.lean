/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MinorEnergy
import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Absolute bound for a minor

The eigenvalues of the row Gram matrix are nonnegative, sum to the energy,
and multiply to the determinant squared.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace TDCSG.Tensor

variable {I K : Type*} [Fintype I] [Fintype K]

private theorem prod_le_mean_pow [Nonempty I] (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / Fintype.card I) ^ Fintype.card I := by
  have hp : 0 < (Fintype.card I : ℝ) := by positivity
  have h := Real.geom_mean_le_arith_mean univ (fun _ ↦ 1) z
    (by simp) (by simpa using hp) (fun i _ ↦ hz i)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Real.rpow_one, one_mul] at h
  have hn : 0 ≤ ∏ i, z i := prod_nonneg fun i _ ↦ hz i
  simpa only [Real.rpow_inv_natCast_pow hn Fintype.card_ne_zero] using
    pow_le_pow_left₀ (Real.rpow_nonneg hn _) h (Fintype.card I)

private theorem det_sq_le [DecidableEq I] [Nonempty I] (M : Matrix I I ℝ) :
    M.det ^ 2 ≤ (energy M / Fintype.card I) ^ Fintype.card I := by
  have hp := posSemidef_self_mul_conjTranspose M
  have he : energy M = (M * Mᴴ).trace := by simp [energy, trace, Matrix.mul_apply, sq]
  have hd : M.det ^ 2 = (M * Mᴴ).det := by simp [det_mul, sq]
  rw [he, hd, hp.isHermitian.trace_eq_sum_eigenvalues, hp.isHermitian.det_eq_prod_eigenvalues]
  simpa using prod_le_mean_pow _ hp.eigenvalues_nonneg

/-- Energy is the square of the usual Frobenius norm. -/
theorem sqrt_energy (M : Matrix I K ℝ) : Real.sqrt (energy M) = ‖M‖ := by
  simp [energy, frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_ofNat]

/-- Energy of an injectively indexed restriction does not increase. -/
theorem energy_submatrix {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ)
    {r : I → X} {c : K → Y} (hr : Function.Injective r) (hc : Function.Injective c) :
    energy (M.submatrix r c) ≤ energy M := by
  classical
  unfold energy
  simp only [submatrix_apply]
  rw [← sum_image hr.injOn (f := fun x ↦ ∑ y, M x (c y) ^ 2)]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro i _
    rw [← sum_image hc.injOn (f := fun y ↦ M i y ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

omit [Fintype K] in
private theorem identity_energy [Finite K] [DecidableEq K] (r : I ↪ K) (c : I ↪ K) :
    energy ((1 : Matrix K K ℝ).submatrix r c) ≤ Fintype.card I := by
  let := Fintype.ofFinite K
  calc
    _ ≤ ∑ i : I, ∑ j : K, ((1 : Matrix K K ℝ) (r i) j) ^ 2 := by
      refine sum_le_sum fun i _ ↦ ?_
      simp only [submatrix_apply]
      rw [← sum_image c.injective.injOn (f := fun j ↦ ((1 : Matrix K K ℝ) (r i) j) ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = _ := by simp [Matrix.one_apply]

/-- If the error on the block is at most `δ √s`, every order-`s` minor is at most
`(1 + δ)^s` in absolute value. -/
theorem det_minor_upper [DecidableEq I] [Nonempty I] [DecidableEq K]
    (B E : Matrix K K ℝ) (h : B + E = 1) (r c : I ↪ K)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : energy E ≤ δ ^ 2 * Fintype.card I) :
    |(B.submatrix r c).det| ≤ (1 + δ) ^ Fintype.card I := by
  let M := B.submatrix r c
  have ht : Real.sqrt (energy M) ≤ (1 + δ) * Real.sqrt (Fintype.card I) := by
    have hm : M = (1 : Matrix K K ℝ).submatrix r c - E.submatrix r c := by
      rw [← h, submatrix_add, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]
    rw [sqrt_energy, hm, add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← sqrt_energy]
      exact Real.sqrt_le_sqrt (identity_energy r c)
    · rw [← sqrt_energy, ← Real.sqrt_sq hδ, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt ((energy_submatrix E r.injective c.injective).trans he)
  have ht' := (Real.sqrt_le_iff.mp ht).2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at ht'
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, ← pow_mul, mul_comm, pow_mul]
  exact (det_sq_le M).trans (pow_le_pow_left₀
    (div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    ((div_le_iff₀ (by positivity)).mpr ht') _)

end TDCSG.Tensor

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ZoomDecoderConverse
import Mathlib.Tactic

/-! # Distance of the four compressed Grams from scalar matrices -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open ZoomDecoder
variable {I Y : Type*} [Fintype I] [Fintype Y]

theorem weight_nonneg (A : Matrix Y I ℂ) : 0 ≤ matrixWeight A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem trace_gram (A : Matrix Y I ℂ) : (Aᴴ * A).trace = (matrixWeight A : ℂ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', matrixWeight, Complex.ofReal_sum, Complex.ofReal_pow]

theorem weight_eq (A : Matrix Y I ℂ) : matrixWeight A = (Aᴴ * A).trace.re := by
  rw [trace_gram, Complex.ofReal_re]

theorem weight_adjoint (A : Matrix Y I ℂ) : matrixWeight Aᴴ = matrixWeight A := by
  rw [weight_eq, weight_eq A, conjTranspose_conjTranspose, trace_mul_comm]

theorem weight_smul (c : ℂ) (A : Matrix Y I ℂ) :
    matrixWeight (c • A) = ‖c‖ ^ 2 * matrixWeight A := by
  simp only [matrixWeight, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem weight_parallelogram (A B : Matrix Y I ℂ) :
    matrixWeight (A + B) + matrixWeight (A - B) =
      2 * (matrixWeight A + matrixWeight B) := by
  simp only [weight_eq, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

theorem weight_add_le (A B : Matrix Y I ℂ) :
    matrixWeight (A + B) ≤ 2 * (matrixWeight A + matrixWeight B) := by
  linarith only [weight_parallelogram A B, weight_nonneg (A - B)]

variable [DecidableEq I]

/-- Traceless part of a logical matrix. -/
def center (M : Matrix I I ℂ) : Matrix I I ℂ := M - (M.trace / Fintype.card I) • (1 : Matrix I I ℂ)

theorem center_add (M N : Matrix I I ℂ) : center (M + N) = center M + center N := by
  simp only [center, trace_add, add_div, add_smul]
  abel

theorem center_sub (M N : Matrix I I ℂ) : center (M - N) = center M - center N := by
  simp only [center, trace_sub, sub_div, sub_smul]
  abel

theorem center_smul (z : ℂ) (M : Matrix I I ℂ) : center (z • M) = z • center M := by
  simp only [center, trace_smul, smul_eq_mul, smul_sub, smul_smul, mul_div_assoc]

variable [Nonempty I]

theorem center_scalar (c : ℂ) : center (c • (1 : Matrix I I ℂ)) = 0 := by
  have h : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [center, h]

theorem weight_center (M : Matrix I I ℂ) :
    matrixWeight (center M) = matrixWeight M - ‖M.trace‖ ^ 2 / Fintype.card I := by
  have h : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  suffices H : ((center M)ᴴ * center M).trace =
      (Mᴴ * M).trace - (‖M.trace‖ ^ 2 / (Fintype.card I : ℝ) : ℝ) by
    rw [weight_eq, H, Complex.sub_re, Complex.ofReal_re, ← weight_eq]
  simp only [center, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_sub,
    trace_smul, trace_one, smul_eq_mul, trace_conjTranspose, Complex.star_def, map_div₀,
    map_natCast, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.conj_mul']
  field_simp
  ring

theorem weight_center_le (M : Matrix I I ℂ) : matrixWeight (center M) ≤ matrixWeight M := by
  rw [weight_center]
  exact sub_le_self _ (by positivity)

/-- Losing even one rank forces the Gram to deviate from all scalars. -/
theorem weight_sq_le_of_rank_lt (A : Matrix Y I ℂ) (ha : A.rank < Fintype.card I) :
    matrixWeight A ^ 2 ≤ (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) *
      matrixWeight (center (Aᴴ * A)) := by
  have hk : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : ((Aᴴ * A).rank : ℝ) ≤ (Fintype.card I : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (rank_mul_le_right Aᴴ A).trans_lt ha
  have h := (trace_sq_le_rank_weight (Aᴴ * A)).trans
    (mul_le_mul_of_nonneg_right hb (weight_nonneg _))
  rw [trace_gram, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [weight_center, trace_gram, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hk.le]

/-- Both signs have deficient rank. Their Gram deviations force a joint
lower bound on the four compressed Grams, including the mixed terms. -/
theorem signed_obstruction (F G : Matrix Y I ℂ)
    (hp : (F + G).rank < Fintype.card I) (hm : (F - G).rank < Fintype.card I) :
    (matrixWeight F + matrixWeight G) ^ 2 ≤
      (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) * 2 *
        (matrixWeight (center (Fᴴ * F)) + matrixWeight (center (Gᴴ * G)) +
          matrixWeight (center (Fᴴ * G)) + matrixWeight (center (Gᴴ * F))) := by
  let U := center (Fᴴ * F) + center (Gᴴ * G)
  let V := center (Fᴴ * G) + center (Gᴴ * F)
  have h₁ : center ((F + G)ᴴ * (F + G)) = U + V := by
    simp only [conjTranspose_add, Matrix.mul_add, Matrix.add_mul, center_add, U, V]
    abel
  have h₂ : center ((F - G)ᴴ * (F - G)) = U - V := by
    simp only [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, center_sub, U, V]
    abel
  have h := add_le_add (weight_sq_le_of_rank_lt _ hp) (weight_sq_le_of_rank_lt _ hm)
  rw [h₁, h₂, ← mul_add, weight_parallelogram] at h
  have hk : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hd := mul_le_mul_of_nonneg_left (add_le_add
    (weight_add_le (center (Fᴴ * F)) (center (Gᴴ * G)))
    (weight_add_le (center (Fᴴ * G)) (center (Gᴴ * F))))
    (show 0 ≤ (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hk))
  have hs := sq_nonneg (matrixWeight (F + G) - matrixWeight (F - G))
  have he := congrArg (fun x : ℝ ↦ x ^ 2) (weight_parallelogram F G)
  dsimp only [U, V] at h
  linarith only [he, hs, h, hd]

end TDCSG.Physics.MarkerRate

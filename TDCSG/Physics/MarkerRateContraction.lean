/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateRank
import Mathlib.Tactic

/-! # Contraction estimates for complete decoder blocks -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open ZoomDecoder
open scoped ComplexOrder

variable {I Y D : Type*} [Fintype I] [Fintype Y] [Fintype D] [DecidableEq I]

theorem adjoint_contraction [DecidableEq Y] {X : Matrix Y I ℂ}
    (hX : (1 - Xᴴ * X).PosSemidef) : (1 - X * Xᴴ).PosSemidef := by
  have h := (posSemidef_self_mul_conjTranspose (1 - X * Xᴴ)).add
    (hX.mul_mul_conjTranspose_same X)
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc] at h
  convert h using 1
  abel

theorem weight_le_card {X : Matrix Y I ℂ} (hX : (1 - Xᴴ * X).PosSemidef) :
    matrixWeight X ≤ Fintype.card I := by
  have h := hX.trace_nonneg.1
  rw [trace_sub, trace_one, Complex.sub_re, Complex.natCast_re, ← weight_eq] at h
  exact sub_nonneg.mp h

theorem weight_adjoint_mul_le {X : Matrix Y I ℂ} (hX : (1 - Xᴴ * X).PosSemidef)
    (E : Matrix Y I ℂ) : matrixWeight (Xᴴ * E) ≤ matrixWeight E := by
  classical
  have h := ((adjoint_contraction hX).conjTranspose_mul_mul_same E).trace_nonneg.1
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re,
    Matrix.mul_assoc] at h
  rw [weight_eq, weight_eq E, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact sub_nonneg.mp h

omit [DecidableEq I] in
/-- Stack the output matrices along the Kraus index. -/
def stack (T : D → Matrix I I ℂ) : Matrix (D × I) I ℂ := Matrix.of fun di j ↦ T di.1 di.2 j

omit [DecidableEq I] in
theorem stack_gram (T U : D → Matrix I I ℂ) :
    (stack T)ᴴ * stack U = ∑ i, (T i)ᴴ * U i := by
  ext i j
  simp only [stack, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type]

omit [DecidableEq I] in
theorem weight_stack (T : D → Matrix I I ℂ) :
    matrixWeight (stack T) = ∑ i, matrixWeight (T i) := by
  simp only [weight_eq, stack_gram, trace_sum, Complex.re_sum]

/-- Replace each output matrix by its closest scalar matrix. -/
def flat (T : D → Matrix I I ℂ) : Matrix (D × I) I ℂ :=
  stack fun i ↦ ((T i).trace / Fintype.card I) • (1 : Matrix I I ℂ)

/-- Total squared distance of the output blocks from the scalar subspace. -/
def defect (T : D → Matrix I I ℂ) : ℝ := matrixWeight (stack T - flat T)

theorem defect_nonneg (T : D → Matrix I I ℂ) : 0 ≤ defect T := weight_nonneg _

theorem flat_gram (T U : D → Matrix I I ℂ) :
    (flat T)ᴴ * flat U = (∑ d, conj ((T d).trace / Fintype.card I) *
      ((U d).trace / Fintype.card I)) • (1 : Matrix I I ℂ) := by
  simp only [flat, stack_gram, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Finset.sum_smul, mul_comm]

variable [Nonempty I]

theorem defect_eq (T : D → Matrix I I ℂ) :
    defect T = matrixWeight (stack T) - (∑ i, ‖(T i).trace‖ ^ 2) / Fintype.card I := by
  have he : stack T - flat T = stack (fun d ↦ center (T d)) := rfl
  rw [defect, he, weight_stack, weight_stack]
  simp only [weight_center, Finset.sum_sub_distrib, Finset.sum_div]

theorem flat_contraction (T : D → Matrix I I ℂ) (hT : (1 - (stack T)ᴴ * stack T).PosSemidef) :
    (1 - (flat T)ᴴ * flat T).PosSemidef := by
  have hk : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := defect_nonneg T
  rw [defect_eq] at h
  have hc := (div_le_iff₀ hk).mp ((sub_nonneg.mp h).trans (weight_le_card hT))
  rw [flat_gram]
  nth_rw 1 [← one_smul ℂ (1 : Matrix I I ℂ)]
  rw [← sub_smul]
  apply PosSemidef.one.smul
  simp only [Complex.conj_mul', norm_div, Complex.norm_natCast, div_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.le_def, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, Complex.one_re,
    Complex.one_im, sub_zero, and_true, ← Finset.sum_div]
  rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul, sq]
  exact hc

/-- Expansion around the nearest scalar blocks, using contractivity of
both the physical stack and its scalar approximation. -/
theorem centered_gram_le (T U : D → Matrix I I ℂ)
    (hT : (1 - (stack T)ᴴ * stack T).PosSemidef)
    (hU : (1 - (stack U)ᴴ * stack U).PosSemidef) :
    matrixWeight (center ((stack T)ᴴ * stack U)) ≤ 2 * (defect T + defect U) := by
  let E := (stack T - flat T)ᴴ * stack U
  let F := (flat T)ᴴ * (stack U - flat U)
  have he : E + F = (stack T)ᴴ * stack U - (flat T)ᴴ * flat U := by
    simp only [E, F, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have ht : matrixWeight E ≤ defect T := by
    dsimp only [E]
    rw [← weight_adjoint, conjTranspose_mul, conjTranspose_conjTranspose]
    exact weight_adjoint_mul_le hU _
  have hu : matrixWeight F ≤ defect U := weight_adjoint_mul_le (flat_contraction T hT) _
  have hc := weight_center_le (E + F)
  rw [he, center_sub, flat_gram, center_scalar, sub_zero] at hc
  rw [flat_gram] at he
  exact hc.trans (by
    rw [← he]
    exact (weight_add_le E F).trans (mul_le_mul_of_nonneg_left (add_le_add ht hu) (by norm_num)))

end TDCSG.Physics.MarkerRate

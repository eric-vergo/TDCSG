/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinFlipSpectral

/-! # The marginal after averaging with its spin flip -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Fin 2 → Word 3 → ℂ} {t : Fin 3} {X : Index → H}

/-- The isometry preserves the erased matrix units even on its failure output. -/
def HasGram (X : Index → H) (V : Fin 2 → Word 3 → ℂ) (t : Fin 3) : Prop :=
  ∀ i j a b, ⟪X (i, a), X (j, b)⟫_ℂ = gram V t i j a b

private theorem complement (hc : IsCode V) (t : Fin 3) (i j : Fin 2) (a b : Bool) :
    (if a then (-1 : ℂ) else 1) * (if b then -1 else 1) * gram V t i j (!b) (!a) =
    (if a = b then if i = j then 1 else 0 else 0) - gram V t i j a b := by
  have h := gram_sum hc t i j
  cases a <;> cases b <;> simp [← h]

private theorem block (hc : IsCode V) (hx : HasGram X V t) (i j : Fin 2) (a b : Bool) :
    doubled X X (i, a) (j, b) =
    if i = j then (if a = b then 1 else 0) + (gram V t i i a b - gram V t (1 - i) (1 - i) a b)
    else 2 * gram V t i j a b := by
  unfold HasGram at hx
  simp only [doubled, Matrix.of_apply, flip, sign, hx, gram_conj]
  rw [mul_mul_mul_comm, mul_assoc, complement hc]
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

theorem HasGram.trace (hx : HasGram X V t) (hc : IsCode V) : (doubled X X).trace = 4 := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, block hc hx]
  ring

private theorem trace_square (X : Index → H) :
    ((doubled X X) * (doubled X X)).trace.re =
      ∑ a, ∑ b, ∑ i, ∑ j, Complex.normSq (doubled X X (i, a) (j, b)) := by
  let A := doubled X X
  have h : (A * A).trace.re = ∑ p, ∑ q, Complex.normSq (A p q) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have he : conj (A p q) = A q p := (doubled_hermitian X).apply q p
    rw [← he, Complex.mul_conj, Complex.ofReal_re]
  rw [h, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Fintype.sum_prod_type_right (α₁ := Fin 2) (α₂ := Bool)]
  rw [Finset.sum_comm]

/-- Squared Frobenius norm of the doubled matrix. Divide by sixteen for purity. -/
theorem HasGram.purity (hx : HasGram X V t) (hc : IsCode V) :
    ((doubled X X) * (doubled X X)).trace.re = 4 + 8 * leak V t := by
  rw [trace_square]
  have h (a b : Bool) : (∑ i, ∑ j, Complex.normSq (doubled X X (i, a) (j, b))) =
      (if a = b then (2 : ℝ) else 0) +
      2 * Complex.normSq (gram V t 0 0 a b - gram V t 1 1 a b) +
      4 * Complex.normSq (gram V t 0 1 a b) + 4 * Complex.normSq (gram V t 0 1 b a) := by
    norm_num [Fin.sum_univ_two, block hc hx, ← gram_conj V t 0 1 b a]
    split_ifs <;> simp [Complex.normSq_apply] <;> ring
  simp_rw [h]
  simp only [leak, Fintype.sum_bool]
  norm_num
  ring

end TDCSG.Tiling.SpinFlip

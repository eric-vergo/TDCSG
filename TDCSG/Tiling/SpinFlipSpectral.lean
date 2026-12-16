/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinFlipShadow
public import Mathlib.Analysis.Matrix.Spectrum

/-! # A two-copy trace estimate for a qubit and its reference -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

open Matrix Unitary

/-- The ordered reference and lost-bit indices. -/
abbrev Index := Fin 2 × Bool

/-- Complement both indices. -/
def flip (i : Index) : Index := (1 - i.1, !i.2)

/-- Sign of the tensor square of the antisymmetric qubit form. -/
def sign (i : Index) : ℂ :=
  (if i.1 = 0 then 1 else -1) * (if i.2 then -1 else 1)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Gram pairing plus its spin flip, without the averaging factor. -/
def doubled (X Y : Index → H) : Matrix Index Index ℂ :=
  Matrix.of fun i j ↦ ⟪X i, Y j⟫_ℂ + sign i * sign j * conj ⟪X (flip i), Y (flip j)⟫_ℂ

theorem doubled_hermitian (X : Index → H) : (doubled X X).IsHermitian := by
  have hs (i : Index) : conj (sign i) = sign i := by unfold sign; split_ifs <;> simp
  ext i j
  simp only [doubled, conjTranspose_apply, of_apply, Complex.star_def, map_add, map_mul,
    hs, inner_conj_symm]
  ring

private def rotate (U : Matrix Index Index ℂ) (i : Index) (X : Index → H) :
    WithLp 2 (H × H) :=
  WithLp.toLp 2 (∑ j, U j i • X j, ∑ j, conj (sign j * U j i) • X (flip j))

private theorem rotate_re (U : Matrix Index Index ℂ) (i : Index) (X Y : Index → H) :
    ((star U * doubled X Y * U) i i).re = (⟪rotate U i X, rotate U i Y⟫_ℂ).re := by
  have hs (j : Index) : conj (sign j) = sign j := by unfold sign; split_ifs <;> simp
  change _ = (⟪∑ j, U j i • X j, ∑ j, U j i • Y j⟫_ℂ +
    ⟪∑ j, conj (sign j * U j i) • X (flip j),
      ∑ j, conj (sign j * U j i) • Y (flip j)⟫_ℂ).re
  have hc (x y : ℂ) : (x + y).re = (x + conj y).re := by simp
  rw [hc]
  congr 1
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    doubled, of_apply, Finset.sum_mul, Finset.mul_sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right,
    map_sum, map_mul, hs, starRingEnd_self_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem rotate_norm (U : Matrix Index Index ℂ) (i : Index) (X : Index → H) :
    ((star U * doubled X X * U) i i).re = ‖rotate U i X‖ ^ 2 := by
  rw [rotate_re, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private theorem trace_basis (U : unitary (Matrix Index Index ℂ)) (A : Matrix Index Index ℂ) :
    (star (↑U : Matrix Index Index ℂ) * A * (↑U : Matrix Index Index ℂ)).trace = A.trace := by
  rw [trace_mul_cycle, U.property.2, one_mul]

/-- Test against vectors whose doubled Gram matrix is scalar. The witnesses
are the eigenvalues of half the doubled input Gram matrix. -/
theorem spectral_bound (X Y : Index → H) (d : ℝ) (hd : 0 ≤ d)
    (hy : doubled Y Y = (d : ℂ) ^ 2 • (1 : Matrix Index Index ℂ))
    (ht : (doubled X X).trace = 4) :
    ∃ x : Index → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 2 ∧
      4 * (∑ i, x i ^ 2) = ((doubled X X) * (doubled X X)).trace.re ∧
      (doubled X Y).trace.re ≤ Real.sqrt 2 * (∑ i, Real.sqrt (x i)) * d := by
  let h := doubled_hermitian X
  let U := h.eigenvectorUnitary
  let M : Matrix Index Index ℂ := ↑U
  let p := h.eigenvalues
  have he : star M * doubled X X * M = diagonal fun i ↦ (p i : ℂ) := by
    simpa only [conjStarAlgAut_star_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using h.conjStarAlgAut_star_eigenvectorUnitary
  have hn (i : Index) : p i = ‖rotate M i X‖ ^ 2 := by
    rw [← rotate_norm, he, diagonal_apply_eq, Complex.ofReal_re]
  have hm (i : Index) : ‖rotate M i Y‖ = d := by
    apply (sq_eq_sq₀ (norm_nonneg _) hd).mp
    rw [← rotate_norm, hy, mul_smul_comm, smul_mul_assoc, mul_one,
      show star M * M = 1 from coe_star_mul_self U, Matrix.smul_apply, one_apply_eq]
    simp [sq]
  refine ⟨fun i ↦ p i / 2, fun i ↦ by dsimp; rw [hn]; positivity, ?_, ?_, ?_⟩
  · have ht' := trace_basis U (doubled X X)
    rw [he, ht, trace_diagonal, ← Complex.ofReal_sum] at ht'
    rw [← Finset.sum_div]
    have := congrArg Complex.re ht'
    norm_num at this
    linarith
  · have hp' := congrArg (fun A : Matrix Index Index ℂ ↦ (A * A).trace) he
    rw [Matrix.mul_assoc _ M _, ← Matrix.mul_assoc M _ _, ← Matrix.mul_assoc M _ _,
      show M * star M = 1 from coe_mul_star_self U, one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (star M), trace_basis U, diagonal_mul_diagonal, trace_diagonal] at hp'
    rw [hp', Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [div_pow, ← Finset.sum_div]
    simp only [sq]
    linarith
  · rw [← trace_basis U (doubled X Y), Matrix.trace, Complex.re_sum, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ((star M * doubled X Y * M) i i).re ≤ _
    rw [rotate_re, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ (by norm_num),
      hn, Real.sqrt_sq (norm_nonneg _), ← hm i]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

end TDCSG.Tiling.SpinFlip

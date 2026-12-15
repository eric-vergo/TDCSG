/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritPerfectFactor
import Mathlib.Tactic

/-!
# Schmidt coordinates of a unit vector in two qubits

After diagonalizing the left Gram matrix, normalize the two rows. A zero
row is filled with a conjugated orthogonal vector to keep the change of basis
unitary at the product endpoints.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail.Perfect

open MemoryTail

private lemma zero_row (Y : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2)
    (h : (Y * Yᴴ) i i = 0) : ∀ j, Y i j = 0 := by
  let X := Y.submatrix (fun _ : Unit ↦ i) id
  have hz : X * Xᴴ = 0 := by
    ext
    exact h
  exact fun j ↦ congrArg (fun M ↦ M () j) (self_mul_conjTranspose_eq_zero.mp hz)

private lemma complete_rows {Y : Matrix (Fin 2) (Fin 2) ℂ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1)
    (hy : Y * Yᴴ = diagonal ![(s : ℂ) ^ 2, (t : ℂ) ^ 2]) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ, R * Rᴴ = 1 ∧
      Y = diagonal ![(s : ℂ), (t : ℂ)] * R := by
  rcases eq_or_lt_of_le hs with h | hs'
  · subst s
    have ht' : t = 1 := by nlinarith
    subst t
    have hz := zero_row Y 0 (by simp [hy])
    have hm : Y 1 0 * conj (Y 1 0) + Y 1 1 * conj (Y 1 1) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 1 1) hy
    refine ⟨!![conj (Y 1 1), -conj (Y 1 0); Y 1 0, Y 1 1], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply] <;> first | ring1 | linear_combination hm
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hz]
  rcases eq_or_lt_of_le ht with h | ht'
  · subst t
    have hs'' : s = 1 := by nlinarith
    subst s
    have hz := zero_row Y 1 (by simp [hy])
    have hm : Y 0 0 * conj (Y 0 0) + Y 0 1 * conj (Y 0 1) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M ↦ M 0 0) hy
    refine ⟨!![Y 0 0, Y 0 1; -conj (Y 0 1), conj (Y 0 0)], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply] <;> first | ring1 | linear_combination hm
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hz]
  let X := diagonal ![(s : ℂ)⁻¹, (t : ℂ)⁻¹]
  have hx : Xᴴ = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hn₁ : (s : ℂ) ≠ 0 := by positivity
  have hn₂ : (t : ℂ) ≠ 0 := by positivity
  refine ⟨X * Y, ?_, ?_⟩
  · rw [conjTranspose_mul, hx, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hy,
      show X = _ from rfl, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, hn₁, hn₂, ← mul_assoc]
  · rw [← Matrix.mul_assoc, show X = _ from rfl, diagonal_mul_diagonal]
    have he : (fun i ↦ ![(s : ℂ), (t : ℂ)] i * ![(s : ℂ)⁻¹, (t : ℂ)⁻¹] i) =
        fun _ ↦ 1 := by
      funext i
      fin_cases i <;> simp [hn₁, hn₂]
    rw [he, diagonal_one, Matrix.one_mul]

variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]

/-- The Schmidt vector in computational coordinates. -/
def normal (s t : ℝ) (x : Fin 2 × Fin 2) : ℂ :=
  diagonal ![(s : ℂ), (t : ℂ)] x.1 x.2

/-- Unitary local coordinates for any unit vector in two qubits. -/
theorem schmidt (hA : Fintype.card A = 2) (hC : Fintype.card C = 2) (b : A × C → ℂ)
    (hb : (∑ j, b j * star (b j)) = 1) :
    ∃ (s t : ℝ) (U : Matrix (Fin 2) A ℂ) (F : Matrix (Fin 2) C ℂ),
      0 ≤ s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧
      (U ⊗ₖ F) *ᵥ b = normal s t := by
  let α : Fin 2 ≃ A := Fintype.equivOfCardEq (by simp [hA])
  let γ : Fin 2 ≃ C := Fintype.equivOfCardEq (by simp [hC])
  let M : Matrix A C ℂ := of fun i j ↦ b (i, j)
  let h := posSemidef_self_mul_conjTranspose M
  let V : Matrix A A ℂ := h.isHermitian.eigenvectorUnitary
  let U := Vᴴ.submatrix α id
  let Y := (U * M).submatrix id γ
  let d (i : Fin 2) := h.isHermitian.eigenvalues (α i)
  have hv : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := by
    unfold U
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose, ← submatrix_mul _ _ α id α
      Function.bijective_id, hv, submatrix_one_equiv]
  have hy : Y * Yᴴ = diagonal (fun i ↦ (d i : ℂ)) := by
    have hv' : Vᴴ * (M * Mᴴ) * V = diagonal (fun i ↦ (h.isHermitian.eigenvalues i : ℂ)) :=
      diagonalize h.isHermitian
    unfold Y
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, ← Matrix.mul_assoc]
    unfold U
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose]
    simpa only [submatrix_mul _ _ α id α Function.bijective_id,
      submatrix_mul _ _ α id id Function.bijective_id, submatrix_id_id,
      submatrix_diagonal_equiv, Function.comp_def, d] using
        congrArg (fun D ↦ D.submatrix α α) hv'
  have hm : (M * Mᴴ).trace = 1 := by
    simpa only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, M, of_apply,
      Fintype.sum_prod_type] using hb
  have hd : d 0 + d 1 = 1 := by
    rw [h.isHermitian.trace_eq_sum_eigenvalues, ← α.sum_comp, Fin.sum_univ_two] at hm
    simpa [d] using congrArg Complex.re hm
  let s := Real.sqrt (d 0)
  let t := Real.sqrt (d 1)
  have hs : s ^ 2 = d 0 := Real.sq_sqrt (h.eigenvalues_nonneg _)
  have ht : t ^ 2 = d 1 := Real.sq_sqrt (h.eigenvalues_nonneg _)
  have hn : s ^ 2 + t ^ 2 = 1 := by rw [hs, ht, hd]
  have hy' : Y * Yᴴ = diagonal ![(s : ℂ) ^ 2, (t : ℂ) ^ 2] := by
    rw [hy, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hs, ht]
    congr 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨R, hr, hR⟩ := complete_rows (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hn hy'
  let F := Rᴴᵀ.submatrix id γ.symm
  have hf : F * Fᴴ = 1 := by
    have ht' : Rᴴᵀ * Rᴴᵀᴴ = 1 := by
      simpa only [transpose_mul, transpose_one, show Rᴴᵀᴴ = Rᵀ by ext; simp] using
        congrArg Matrix.transpose hr
    unfold F
    rw [conjTranspose_submatrix, submatrix_mul_equiv, ht', submatrix_id_id]
  refine ⟨s, t, U, F, Real.sqrt_nonneg _, Real.sqrt_nonneg _, hn,
    (mul_eq_one_comm_of_equiv α).mp hu, hu, (mul_eq_one_comm_of_equiv γ).mp hf, hf, ?_⟩
  have hdiag : U * M * Fᵀ = diagonal ![(s : ℂ), (t : ℂ)] := by
    have hfy : Y * Rᴴ = U * M * Fᵀ := by
      unfold Y F
      simpa only [submatrix_id_id, transpose_submatrix, transpose_transpose]
        using submatrix_id_mul_right (U * M) Rᴴ id γ
    rw [← hfy, hR, Matrix.mul_assoc, hr, Matrix.mul_one]
  funext ⟨i, j⟩
  rw [normal, ← hdiag]
  simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, transpose_apply, M, of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

end TDCSG.Physics.SurplusMemory.JointTail.Perfect

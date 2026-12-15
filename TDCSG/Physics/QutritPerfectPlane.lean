/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritPerfectSchmidt
public import TDCSG.Physics.QutritPerfectBlocks
import Mathlib.Tactic

/-!
# Coordinates of the three-plane and transport of the physical difference
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail.Perfect

open MemoryTail

open QutritBlocks

/-- Columns `01, 10, t·00 - s·11` in the two remaining qubits. -/
def plane (s t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  of fun x ↦ ![![![0, 0, (t : ℂ)], ![1, 0, 0]], ![![0, 1, 0], ![0, 0, -s]]] x.1 x.2

theorem plane_isometry {s t : ℝ} (hn : s ^ 2 + t ^ 2 = 1) :
    (plane s t)ᴴ * plane s t = 1 := by
  have hc : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [plane, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Matrix.one_apply]
  linear_combination hc

/-- The normal gives the entire missing projection. -/
theorem plane_projector {s t : ℝ} (hn : s ^ 2 + t ^ 2 = 1) :
    plane s t * (plane s t)ᴴ = 1 - vecMulVec (normal s t) (star (normal s t)) := by
  have hc : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [plane, normal, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply, vecMulVec_apply] <;> first | ring1 | linear_combination hc

variable {A C I : Type*} [Fintype A] [Fintype C] [Fintype I]
  [DecidableEq A] [DecidableEq C] [DecidableEq I]
  {W : Matrix (A × C) I ℂ} {s t : ℝ}

/-- Local bases for the two qubits and a reference basis for the logical columns. -/
structure Frame (W : Matrix (A × C) I ℂ) (s t : ℝ) where
  /-- First output basis. -/
  U : Matrix (Fin 2) A ℂ
  /-- Survivor basis. -/
  F : Matrix (Fin 2) C ℂ
  /-- Input basis. -/
  R : Matrix I (Fin 3) ℂ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  survivor : Fᴴ * F = 1
  input : Rᴴ * R = 1
  reference : R * Rᴴ = 1
  aligned : (U ⊗ₖ F) * W * R = plane s t

/-- Every three-plane is carried to the canonical one by local unitaries on the two
qubits and an input basis change. -/
theorem exists_frame (hW : Wᴴ * W = 1) (hA : Fintype.card A = 2)
    (hC : Fintype.card C = 2) (hI : Fintype.card I = 3) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ Nonempty (Frame W s t) := by
  have ht : (1 - W * Wᴴ).trace = 1 := by
    rw [trace_sub, trace_mul_comm, hW, trace_one, trace_one]
    norm_num [hA, hC, hI]
  have hp : (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, sub_self, sub_zero]
  obtain ⟨b, hb, he⟩ := projection_line
    (isHermitian_one.sub (isHermitian_mul_conjTranspose_self W)) ht hp
  obtain ⟨s, t, U, F, hs, ht', hn, hu, hu', hf, hf', hd⟩ := schmidt hA hC b hb
  let T := U ⊗ₖ F
  have hT : T * Tᴴ = 1 := by
    rw [show T = _ from rfl, conjTranspose_kronecker, ← mul_kronecker_mul, hu', hf',
      one_kronecker_one]
  let Y := T * W
  let X := plane s t
  have hx : Xᴴ * X = 1 := plane_isometry hn
  have hxy : Y * Yᴴ = X * Xᴴ := by
    change T *ᵥ b = _ at hd
    have hc : W * Wᴴ = 1 - vecMulVec b (star b) := by rw [← he, sub_sub_cancel]
    rw [show Y = _ from rfl, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc T W, hc, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hT, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, hd]
    exact (plane_projector hn).symm
  let R := Yᴴ * X
  have hr : Rᴴ * R = 1 := by
    unfold R
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Y, hxy, Matrix.mul_assoc X, hx, Matrix.mul_one, hx]
  have hr' : R * Rᴴ = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (show Fintype.card (Fin 3) =
      Fintype.card I by simp [hI]))).mp hr
  refine ⟨s, t, hs, ht', hn, ⟨⟨U, F, R, hu, hu', hf, hr, hr', ?_⟩⟩⟩
  change Y * (Yᴴ * X) = X
  rw [← Matrix.mul_assoc, hxy, Matrix.mul_assoc, hx, Matrix.mul_one]

private lemma index_bijective : Function.Bijective QutritBlocks.index := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide, by simp⟩

private lemma plane_amp (s t : ℝ) :
    (reshape (plane s t)).submatrix QutritBlocks.index id = amp s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

namespace Frame

private lemma amplitudes (f : Frame W s t) :
    (f.U ⊗ₖ f.Rᵀ) * reshape W * f.Fᵀ = reshape (plane s t) := by
  rw [← f.aligned]
  ext ⟨a, i⟩ c
  simp only [reshape, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type,
    transpose_apply, of_apply, sum_mul]
  rw [sum_comm, sum_comm (s := univ (α := I)) (t := univ (α := A))]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Rotate both erased and reference indices. The reference gets the transpose
of the input basis change. -/
def testBasis (f : Frame W s t) : Matrix (Fin 6) (A × I) ℂ :=
  (f.U ⊗ₖ f.Rᵀ).submatrix QutritBlocks.index id

theorem isometry (f : Frame W s t) : f.testBasisᴴ * f.testBasis = 1 := by
  have hR : f.Rᵀᴴ * f.Rᵀ = 1 := by
    simpa only [transpose_mul, transpose_one, conjTranspose_transpose_eq_transpose_conjTranspose]
      using congrArg Matrix.transpose f.reference
  unfold testBasis
  rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ index_bijective,
    submatrix_id_id, conjTranspose_kronecker, ← mul_kronecker_mul, f.left, hR, one_kronecker_one]

/-- The actual difference, multiplied by three, in the six witness coordinates. -/
theorem difference (f : Frame W s t) (hI : Fintype.card I = 3) (σ : Matrix A A ℂ) :
    (3 : ℂ) • (f.testBasis * (erasedRef W - decoupled σ) * f.testBasisᴴ) =
      diff s t (f.U * σ * f.Uᴴ) := by
  let T := f.U ⊗ₖ f.Rᵀ
  have hF : f.Fᵀ * f.Fᵀᴴ = 1 := by
    simpa only [transpose_mul, transpose_one, conjTranspose_transpose_eq_transpose_conjTranspose]
      using congrArg Matrix.transpose f.survivor
  have hR : f.Rᵀ * f.Rᵀᴴ = 1 := by
    simpa only [transpose_mul, transpose_one, conjTranspose_transpose_eq_transpose_conjTranspose]
      using congrArg Matrix.transpose f.input
  have h₁ : T * (reshape W * (reshape W)ᴴ) * Tᴴ =
      reshape (plane s t) * (reshape (plane s t))ᴴ := by
    rw [← f.amplitudes, conjTranspose_mul, Matrix.mul_assoc _ f.Fᵀ,
      ← Matrix.mul_assoc f.Fᵀ, hF, Matrix.one_mul, conjTranspose_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc T]
    simp only [T, Matrix.mul_assoc]
  have h₂ : T * (σ ⊗ₖ (1 : Matrix I I ℂ)) * Tᴴ =
      (f.U * σ * f.Uᴴ) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    unfold T
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hR]
  have h₃ : (3 : ℂ) • (erasedRef W - decoupled σ) =
      reshape W * (reshape W)ᴴ - σ ⊗ₖ (1 : Matrix I I ℂ) := by
    rw [erasedRef, decoupled, kronecker_smul, ← smul_sub, hI, smul_smul]
    norm_num
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, h₃, Matrix.mul_sub, Matrix.sub_mul]
  unfold testBasis diff
  rw [conjTranspose_submatrix, ← plane_amp, conjTranspose_submatrix,
    ← submatrix_mul _ _ _ id _ Function.bijective_id, ← h₁, ← h₂]
  simp only [submatrix_mul _ _ QutritBlocks.index id QutritBlocks.index Function.bijective_id,
    submatrix_mul _ _ QutritBlocks.index id id Function.bijective_id, submatrix_id_id, T]

end Frame

end TDCSG.Physics.SurplusMemory.JointTail.Perfect

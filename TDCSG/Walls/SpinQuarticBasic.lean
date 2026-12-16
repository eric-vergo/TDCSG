/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.HiddenSpinBranches

/-! # Bilinear spin flip on the hidden-loss amplitude matrices -/

@[expose] public noncomputable section

namespace TDCSG.Walls.SpinQuartic

open Matrix
open scoped ComplexConjugate
open TDCSG.Tiling.SpinFlip (Index sign)
open TDCSG.Tiling.SpinReference (Code)

local notation "spinFlip" => TDCSG.Tiling.SpinFlip.flip

abbrev Mat := Matrix Index Index ℂ

/-- Rows are the two retained bits. Columns are the reference index and lost bit. -/
def flatten (V : Code) : Mat :=
  Matrix.of fun r c ↦ V c.1 ![c.2, r.1 == 1, r.2]

/-- The prescribed increasing order on the retained bits. -/
def increasing (V : Code) (t : Fin 3) : Mat := flatten (HiddenSpin.increasing V t)

/-- The prescribed cyclic order on the retained bits. -/
def cyclic (V : Code) (t : Fin 3) : Mat := flatten (HiddenSpin.cyclic V t)

/-- The tensor square of the antisymmetric qubit form. -/
def J : Mat := Matrix.of fun i j ↦ if spinFlip i = j then sign i else 0

/-- The bilinear spin flip, using transpose with no conjugation. -/
def sharp (X : Mat) : Mat := J * Xᵀ * J

/-- The quadratic matrix product underlying the trace invariants. -/
def kernel (X : Mat) : Mat := sharp X * X

/-- The trace of the quadratic spin-flip product. -/
def quadratic (X : Mat) : ℂ := (kernel X).trace

/-- The second trace moment of the quadratic spin-flip product. -/
def quartic (X : Mat) : ℂ := ((kernel X) ^ 2).trace

theorem flatten_apply (V : Code) (r c : Index) :
    flatten V r c = V c.1 ![c.2, r.1 == 1, r.2] := rfl

private theorem flip_flip (i : Index) : spinFlip (spinFlip i) = i := by
  revert i
  decide

private theorem sign_flip (i : Index) : sign (spinFlip i) = sign i := by
  rcases i with ⟨i, b⟩
  fin_cases i <;> cases b <;> norm_num [TDCSG.Tiling.SpinFlip.flip, sign]

private theorem sign_sq (i : Index) : sign i * sign i = 1 := by
  unfold sign
  split_ifs <;> norm_num

private theorem flip_eq_iff (i j : Index) : spinFlip i = j ↔ i = spinFlip j := by
  constructor <;> rintro rfl <;> simp only [flip_flip]

theorem J_mul_apply (X : Mat) (i j : Index) : (J * X) i j = sign i * X (spinFlip i) j := by
  simp [Matrix.mul_apply, J, ite_mul]

theorem mul_J_apply (X : Mat) (i j : Index) : (X * J) i j = X i (spinFlip j) * sign j := by
  simp [Matrix.mul_apply, J, mul_ite, flip_eq_iff, sign_flip]

theorem sharp_apply (X : Mat) (i j : Index) :
    sharp X i j = sign i * sign j * X (spinFlip j) (spinFlip i) := by
  rw [sharp, mul_J_apply, J_mul_apply, transpose_apply]
  ring

@[simp] theorem J_mul_J : J * J = 1 := by
  ext i j
  rw [J_mul_apply, Matrix.one_apply]
  simp [J, flip_flip, sign_flip, mul_ite, sign_sq, eq_comm]

@[simp] theorem transpose_J : Jᵀ = J := by
  ext i j
  simp only [transpose_apply, J, of_apply]
  by_cases h : spinFlip i = j
  · subst j
    simp [flip_flip, sign_flip]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((flip_eq_iff _ _).1 h').symm)]

@[simp] theorem conjTranspose_J : Jᴴ = J := by
  ext i j
  simp only [conjTranspose_apply, J, of_apply]
  change conj (if spinFlip j = i then sign j else 0) = _
  have h := congrArg (fun A : Mat ↦ A i j) transpose_J
  change (if spinFlip j = i then sign j else 0) = _ at h
  rw [h]
  simp only [J, of_apply, sign]
  split_ifs <;> simp

@[simp] theorem sharp_one : sharp (1 : Mat) = 1 := by
  simp [sharp]

theorem sharp_mul (X Y : Mat) : sharp (X * Y) = sharp Y * sharp X := by
  simp only [sharp, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J J, J_mul_J, one_mul]

@[simp] theorem sharp_sharp (X : Mat) : sharp (sharp X) = X := by
  simp only [sharp, transpose_mul, transpose_J, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J J, J_mul_J, one_mul, mul_one]

theorem sharp_conjTranspose (X : Mat) : sharp Xᴴ = (sharp X)ᴴ := by
  simp only [sharp, conjTranspose_mul, conjTranspose_J, Matrix.mul_assoc]
  congr 1

end TDCSG.Walls.SpinQuartic

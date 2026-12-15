/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailPurifyBasic
import Mathlib.Tactic

/-!
# Overlap of polar comparisons across complementary cuts
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail

variable {N S : Type*} [Fintype N] [Fintype S]

/-- Real inner product of two rectangular arrays. -/
def pairing (X Y : Matrix N S ℂ) : ℝ := (X * Yᴴ).trace.re

theorem pairing_comm (X Y : Matrix N S ℂ) : pairing X Y = pairing Y X := by
  have he := congrArg Complex.re (trace_conjTranspose (Y * Xᴴ))
  simpa [pairing] using he

theorem pairing_add (X Y Z : Matrix N S ℂ) :
    pairing X (Y + Z) = pairing X Y + pairing X Z := by
  simp [pairing, Matrix.mul_add]

private lemma pairing_nonneg (X : Matrix N S ℂ) : 0 ≤ pairing X X :=
  (posSemidef_self_mul_conjTranspose X).trace_nonneg.1

private lemma pairing_sub (X Y : Matrix N S ℂ) :
    pairing (X - Y) (X - Y) = pairing X X + pairing Y Y - 2 * pairing X Y := by
  have h := pairing_comm Y X
  unfold pairing at *
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith only [h]

private lemma pairing_le (X Y : Matrix N S ℂ) :
    2 * pairing X Y ≤ pairing X X + pairing Y Y :=
  sub_nonneg.mp ((pairing_sub X Y) ▸ pairing_nonneg (X - Y) :
    0 ≤ pairing X X + pairing Y Y - 2 * pairing X Y)

theorem pairing_le_sqrt {X Y : Matrix N S ℂ} (hX : pairing X X = 1) :
    pairing X Y ≤ Real.sqrt (pairing Y Y) := by
  let t := pairing X Y
  have ht (Z : Matrix N S ℂ) : pairing ((t : ℂ) • X) Z = t * pairing X Z := by
    simp [pairing, Matrix.smul_mul]
  have he := pairing_nonneg ((t : ℂ) • X - Y)
  rw [pairing_sub, ht, pairing_comm X, ht, ht, hX] at he
  exact Real.le_sqrt_of_sq_le (by unfold t at he; linarith)

theorem pairing_square_sum (X Y : Matrix N S ℂ) :
    pairing (X + Y) (X + Y) = pairing X X + pairing Y Y + 2 * pairing X Y := by
  rw [pairing_add, pairing_comm _ X, pairing_comm _ Y, pairing_add, pairing_add, pairing_comm Y X]
  ring

theorem pairing_contract_left [DecidableEq N] {X : Matrix N S ℂ}
    (hX : (1 - X * Xᴴ).PosSemidef) {R : Matrix N N ℂ} (hr : R.IsHermitian) :
    pairing (R * X) (R * X) ≤ (R * R).trace.re := by
  have h := (hX.mul_mul_conjTranspose_same R).trace_nonneg.1
  simp only [hr.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re,
    Matrix.mul_assoc] at h
  simpa only [pairing, conjTranspose_mul, hr.eq, Matrix.mul_assoc] using sub_nonneg.mp h

private lemma pairing_contract_right [DecidableEq S] {X : Matrix N S ℂ}
    (hX : (1 - Xᴴ * X).PosSemidef) {R : Matrix S S ℂ} (hr : R.IsHermitian) :
    pairing (X * R) (X * R) ≤ (R * R).trace.re := by
  have h := (hX.conjTranspose_mul_mul_same R).trace_nonneg.1
  simp only [hr.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re,
    Matrix.mul_assoc] at h
  rw [pairing, trace_mul_comm, conjTranspose_mul, hr.eq]
  simpa only [Matrix.mul_assoc] using sub_nonneg.mp h

variable {A B C I : Type*}

/-- Reinterpret an array with rows `A × I` and columns `B × C` at the other cut. -/
def exchange (X : Matrix (A × I) (B × C) ℂ) : Matrix (B × I) (A × C) ℂ :=
  of fun x y ↦ X (y.1, x.2) (x.1, y.2)

@[simp] theorem exchange_exchange (X : Matrix (A × I) (B × C) ℂ) :
    exchange (exchange X) = X := rfl

variable [Fintype A] [Fintype B] [Fintype C] [Fintype I]

@[simp] theorem pairing_exchange (X Y : Matrix (A × I) (B × C) ℂ) :
    pairing (exchange X) (exchange Y) = pairing X Y := by
  simp only [pairing, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, exchange,
    of_apply, Fintype.sum_prod_type]
  rw [sum_comm (s := univ (α := B)) (t := univ (α := I)),
    sum_comm (s := univ (α := A)) (t := univ (α := I))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

variable [DecidableEq I] [DecidableEq C]

omit [Fintype B] in
private lemma exchange_left (R : Matrix A A ℂ) (X : Matrix (A × I) (B × C) ℂ) :
    exchange ((R ⊗ₖ (1 : Matrix I I ℂ)) * X) =
      exchange X * (Rᵀ ⊗ₖ (1 : Matrix C C ℂ)) := by
  ext ⟨b, i⟩ ⟨a, c⟩
  simp [exchange, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

private lemma move_left (X Y : Matrix N S ℂ) {R : Matrix N N ℂ} (h : R.IsHermitian) :
    pairing (R * X) Y = pairing X (R * Y) := by
  rw [pairing, pairing, conjTranspose_mul, h.eq, Matrix.mul_assoc, trace_mul_comm R,
    Matrix.mul_assoc]

private lemma move_right (X Y : Matrix N S ℂ) {R : Matrix S S ℂ} (h : R.IsHermitian) :
    pairing X (Y * R) = pairing (X * R) Y := by
  rw [pairing, pairing, conjTranspose_mul, h.eq, Matrix.mul_assoc]

omit [DecidableEq I] in
private lemma weighted_bound [DecidableEq B] {X : Matrix (A × I) (B × C) ℂ}
    (hX : (1 - Xᴴ * X).PosSemidef) {T : Matrix B B ℂ} (hT : T.PosSemidef) :
    let Y := X * (Tᵀ ⊗ₖ (1 : Matrix C C ℂ))
    pairing Y Y ≤ (T * T).trace.re * Fintype.card C := by
  have h := pairing_contract_right hX
    (hT.transpose.kronecker (PosSemidef.one (n := C))).isHermitian
  rw [← mul_kronecker_mul, Matrix.one_mul, ← transpose_mul, trace_kronecker,
    trace_transpose, trace_one] at h
  simpa using h

/-- Moving each local positive factor onto the opposite contraction bounds the
cross term by the common survivor dimension times the average local squared mass. -/
theorem cross [DecidableEq A] [DecidableEq B]
    {X : Matrix (A × I) (B × C) ℂ} {Y : Matrix (B × I) (A × C) ℂ}
    (hX : (1 - Xᴴ * X).PosSemidef) (hY : (1 - Yᴴ * Y).PosSemidef)
    {R : Matrix A A ℂ} {T : Matrix B B ℂ} (hR : R.PosSemidef) (hT : T.PosSemidef) :
    2 * pairing ((R ⊗ₖ (1 : Matrix I I ℂ)) * X) (exchange ((T ⊗ₖ (1 : Matrix I I ℂ)) * Y)) ≤
      (T * T).trace.re * Fintype.card C + (R * R).trace.re * Fintype.card C := by
  have hr := (hR.kronecker (PosSemidef.one (n := I))).isHermitian
  have ht := (hT.transpose.kronecker (PosSemidef.one (n := C))).isHermitian
  rw [exchange_left, move_left _ _ hr, ← Matrix.mul_assoc, move_right _ _ ht]
  apply (pairing_le _ _).trans
  apply add_le_add (weighted_bound hX hT)
  rw [← pairing_exchange, exchange_left, exchange_exchange]
  exact weighted_bound hY hR

end TDCSG.Physics.SurplusMemory.JointTail

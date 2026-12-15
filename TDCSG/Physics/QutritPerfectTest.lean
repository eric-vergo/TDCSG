/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritGap
import Mathlib.Tactic

/-!
# Sharp trace tests by scaled Hermitian involutions

Keep the positive and negative parts through the rectangular change of basis.
Equality in the test holds exactly when the product is positive semidefinite.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail.Perfect

open MemoryTail

open scoped MatrixOrder

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  {H P Q : Matrix N N ℂ} {L : ℝ}

/-- A Hermitian matrix of square `L² I` lies above `-L I`. -/
theorem shifted (hh : H.IsHermitian) (hs : H * H = (L : ℂ) ^ 2 • (1 : Matrix N N ℂ))
    (hl : 0 < L) : ((L : ℂ) • (1 : Matrix N N ℂ) + H).PosSemidef := by
  let X := (L : ℂ) • (1 : Matrix N N ℂ) + H
  have hx : Xᴴ * X = (2 * (L : ℂ)) • X := by
    unfold X
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hh.eq, Complex.star_def,
      Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hs,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, sq, two_mul, add_smul, smul_add, smul_smul]
    abel
  have hl' : (2 * (L : ℂ)) ≠ 0 := by positivity
  have hp := (posSemidef_conjTranspose_mul_self X).smul
    (show 0 ≤ (2 * (L : ℂ))⁻¹ by positivity)
  rwa [hx, inv_smul_smul₀ hl'] at hp

omit [DecidableEq N] in
open scoped Classical in
private lemma trace_product {R : Matrix N N ℂ} (hr : R.PosSemidef) (hp : P.PosSemidef) :
    0 ≤ (R * P).trace.re ∧ ((R * P).trace.re = 0 → R * P = 0) := by
  obtain ⟨X, hx, hX⟩ := root_exists hr
  obtain ⟨Y, hy, hY⟩ := root_exists hp
  have he : ((X * Y)ᴴ * (X * Y)).trace = (R * P).trace := by
    rw [conjTranspose_mul, hx.isHermitian.eq, hy.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc X X, hX, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc, hY, trace_mul_comm]
  have h := (posSemidef_conjTranspose_mul_self (X * Y)).trace_nonneg
  rw [he] at h
  refine ⟨h.1, fun hz ↦ ?_⟩
  have ht : (R * P).trace = 0 := Complex.ext hz h.2.symm
  rw [← he, trace_conjTranspose_mul_self_eq_zero_iff] at ht
  rw [← hX, ← hY, Matrix.mul_assoc, ← Matrix.mul_assoc X Y Y, ht, Matrix.zero_mul,
    Matrix.mul_zero]

private lemma test_part (hh : H.IsHermitian) (hs : H * H = (L : ℂ) ^ 2 • (1 : Matrix N N ℂ))
    (hl : 0 < L) (hp : P.PosSemidef) :
    -(H * P).trace.re ≤ L * P.trace.re ∧
      (-(H * P).trace.re = L * P.trace.re → H * P = -((L : ℂ) • P)) := by
  have h := trace_product (shifted hh hs hl) hp
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul] at h
  exact ⟨by linarith [h.1], fun he ↦ eq_neg_of_add_eq_zero_right (h.2 (by linarith))⟩

private lemma test_parts (hh : H.IsHermitian) (hs : H * H = (L : ℂ) ^ 2 • (1 : Matrix N N ℂ))
    (hl : 0 < L) (hp : P.PosSemidef) (hq : Q.PosSemidef) (hpq : P * Q = 0) :
    (H * (P - Q)).trace.re ≤ L * (P + Q).trace.re ∧
    ((H * (P - Q)).trace.re = L * (P + Q).trace.re ↔ (H * (P - Q)).PosSemidef) := by
  have hx := test_part hh.neg (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hs]) hl hp
  have hy := test_part hh hs hl hq
  rw [Matrix.neg_mul, trace_neg, Complex.neg_re, neg_neg] at hx
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, trace_sub, trace_add, Complex.sub_re, Complex.add_re]
    linarith [hx.1, hy.1]
  · intro he
    rw [Matrix.mul_sub, trace_sub, trace_add, Complex.sub_re, Complex.add_re] at he
    have hx' := neg_inj.mp (hx.2 (by linarith [hy.1]))
    rw [Matrix.mul_sub, hx', hy.2 (by linarith [hx.1]), sub_neg_eq_add, ← smul_add]
    exact (hp.add hq).smul (by positivity)
  · intro he
    have hqp : Q * P = 0 := by
      simpa only [conjTranspose_mul, hp.isHermitian.eq, hq.isHermitian.eq, conjTranspose_zero]
        using congrArg Matrix.conjTranspose hpq
    have ha : H * (P - Q) = (L : ℂ) • (P + Q) := by
      apply (CFC.mul_self_eq_mul_self_iff _ _ he.nonneg
        ((hp.add hq).smul (show 0 ≤ (L : ℂ) by positivity)).nonneg).mp
      conv_lhs => lhs; rw [← he.isHermitian.eq, conjTranspose_mul, hh.eq,
        conjTranspose_sub, hp.isHermitian.eq, hq.isHermitian.eq]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc H H, hs, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hqp, hpq,
        sub_zero, zero_sub, sub_neg_eq_add, add_zero, zero_add]
    rw [ha, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- A trace test after a change of rectangular basis, with an equality criterion. -/
theorem trace_test {D T : Matrix M M ℂ} (hd : D.IsHermitian) (ht : T.IsHermitian)
    (he : D.trace = T.trace) {U : Matrix N M ℂ} (hu : Uᴴ * U = 1)
    (hh : H.IsHermitian) (hs : H * H = (L : ℂ) ^ 2 • (1 : Matrix N N ℂ)) (hl : 0 < L) :
    let X := U * (D - T) * Uᴴ
    (H * X).trace.re ≤ L * traceNorm (hd.sub ht) ∧
      ((H * X).trace.re = L * traceNorm (hd.sub ht) ↔ (H * X).PosSemidef) := by
  obtain ⟨P, Q, hp, hq, hpq, hx, hm⟩ := Clip.split_difference hd ht he
  have hs' : D - T = P - Q := sub_eq_sub_iff_add_eq_add.mpr (hx.trans (add_comm _ _))
  have he' : Q.trace = P.trace := by
    have ht' := congrArg Matrix.trace hx
    rw [trace_add, trace_add, he] at ht'
    exact add_left_cancel ht'
  have h := test_parts hh hs hl (hp.mul_mul_conjTranspose_same U)
    (hq.mul_mul_conjTranspose_same U) (by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul, ← Matrix.mul_assoc P Q, hpq,
        Matrix.zero_mul, Matrix.mul_zero])
  have hs'' : (U * P * Uᴴ + U * Q * Uᴴ).trace.re = traceNorm (hd.sub ht) := by
    rw [trace_add, trace_mul_cycle, trace_mul_cycle U Q, hu, Matrix.one_mul, Matrix.one_mul,
      he', Complex.add_re, hm]
    ring
  dsimp only
  rw [← hs'', hs', Matrix.mul_sub, Matrix.sub_mul]
  exact h

end TDCSG.Physics.SurplusMemory.JointTail.Perfect

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailClip
import Mathlib.Tactic

/-!
# Purity transfer for one encoder and two erased registers
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
open scoped Classical in
private lemma trace_square_le {P : Matrix N N ℂ} (hp : P.PosSemidef) :
    (P * P).trace.re ≤ P.trace.re ^ 2 := by
  let f := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) hp.isHermitian.eigenvectorUnitary
  let a := hp.isHermitian.eigenvalues
  have h : P = f (diagonal fun i ↦ (a i : ℂ)) := hp.isHermitian.spectral_theorem
  rw [h, ← map_mul, diagonal_mul_diagonal]
  simp only [f, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re,
    ← sq]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hp.eigenvalues_nonneg i

/-- Squared Hilbert–Schmidt error is at most half the squared unhalved trace error. -/
theorem trace_square_sub_le {D T : Matrix N N ℂ} (hd : D.IsHermitian) (ht : T.IsHermitian)
    (he : D.trace = T.trace) :
    ((D - T) * (D - T)).trace.re ≤ traceNorm (hd.sub ht) ^ 2 / 2 := by
  obtain ⟨P, Q, hp, hq, hpq, h, hm⟩ := Clip.split_difference hd ht he
  have h₁ : D - T = P - Q := sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
  have h₂ : Q.trace = P.trace := by
    simpa only [trace_add, he, add_right_inj] using congrArg Matrix.trace h
  conv_lhs => rw [h₁]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    trace_mul_comm Q P, hpq, trace_zero, sub_zero, zero_sub, sub_neg_eq_add, Complex.add_re]
  have hb := trace_square_le hp
  have hc := trace_square_le hq
  rw [h₂, hm] at hc
  rw [hm] at hb
  linarith only [hb, hc]

variable {A B C I S : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype S]

/-- Trace over the second factor of a bipartite matrix. -/
def traceOut (D : Matrix (A × I) (A × I) ℂ) : Matrix A A ℂ :=
  of fun a b ↦ ∑ i, D (a, i) (b, i)

@[simp] theorem trace_traceOut (D : Matrix (A × I) (A × I) ℂ) :
    (traceOut D).trace = D.trace := by
  simp [traceOut, trace, Fintype.sum_prod_type]

omit [Fintype A] in
theorem traceOut_posSemidef {D : Matrix (A × I) (A × I) ℂ} (hD : D.PosSemidef) :
    (traceOut D).PosSemidef := by
  have h : traceOut D = ∑ i : I, D.submatrix (fun a ↦ (a, i)) (fun a ↦ (a, i)) := by
    ext a b
    simp [traceOut, Matrix.sum_apply]
  rw [h]
  exact posSemidef_sum _ fun i _ ↦ hD.submatrix _

omit [Fintype A] in
theorem traceOut_add (D T : Matrix (A × I) (A × I) ℂ) :
    traceOut (D + T) = traceOut D + traceOut T := by
  ext
  simp [traceOut, sum_add_distrib]

variable [DecidableEq I] [Nonempty I]

omit [Fintype A] in
@[simp] theorem traceOut_decoupled (σ : Matrix A A ℂ) :
    traceOut (decoupled (I := I) σ) = σ := by
  ext a b
  simp only [traceOut, of_apply, decoupled, kronecker_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_left_comm, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one]

omit [Nonempty I] in
private lemma trace_decoupled_mul (D : Matrix (A × I) (A × I) ℂ) (σ : Matrix A A ℂ) :
    (D * decoupled σ).trace.re = (traceOut D * σ).trace.re / Fintype.card I := by
  have hr (x : ℂ) (r : ℝ) : x.re * r = (x * r).re := by simp
  rw [div_eq_mul_inv, hr, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, traceOut, of_apply,
    decoupled, kronecker_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite,
    mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true, sum_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [mul_assoc]

/-- The exact square decomposition with product target and flat second factor. -/
theorem trace_square_decoupled {D : Matrix (A × I) (A × I) ℂ} (σ : Matrix A A ℂ) :
    ((D - decoupled σ) * (D - decoupled σ)).trace.re =
      (D * D).trace.re - (traceOut D * traceOut D).trace.re / Fintype.card I +
        ((traceOut D - σ) * (traceOut D - σ)).trace.re / Fintype.card I := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [trace_mul_comm (decoupled σ) D, trace_mul_comm σ (traceOut D), trace_decoupled_mul,
    trace_decoupled_mul, traceOut_decoupled]
  ring

/-- Purity of the actual erased output on the maximally mixed input. -/
def purity (V : Matrix (A × S) I ℂ) : ℝ :=
  (traceOut (erasedRef V) * traceOut (erasedRef V)).trace.re

omit [DecidableEq I] [Nonempty I] in
private lemma trace_square_nonneg {D : Matrix I I ℂ} (hd : D.IsHermitian) :
    0 ≤ (D * D).trace.re := by
  have h := (posSemidef_self_mul_conjTranspose D).trace_nonneg.1
  rwa [hd.eq] at h

omit [DecidableEq I] in
open scoped Classical in
/-- Purity can grow by at most the dimension of the discarded factor. -/
theorem trace_square_traceOut_le {D : Matrix (A × I) (A × I) ℂ} (hd : D.PosSemidef) :
    (traceOut D * traceOut D).trace.re / Fintype.card I ≤ (D * D).trace.re := by
  have h := trace_square_nonneg (hd.isHermitian.sub
    (decoupled_posSemidef (I := I) (traceOut_posSemidef hd)).isHermitian)
  rw [trace_square_decoupled, sub_self, Matrix.zero_mul, trace_zero, Complex.zero_re,
    zero_div, add_zero] at h
  exact sub_nonneg.mp h

omit [DecidableEq I] [Nonempty I] [Fintype B] in
private lemma complementary (X : Matrix (A × I) (B × C) ℂ) :
    traceOut (Xᴴ * X) = (traceOut (exchange X * (exchange X)ᴴ))ᵀ := by
  ext b b'
  simp only [traceOut, of_apply, transpose_apply, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_prod_type, exchange]
  rw [sum_comm, sum_comm (s := univ (α := I)) (t := univ (α := A))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [mul_comm]

omit [DecidableEq I] [Nonempty I] in
private lemma gram_square (X : Matrix A B ℂ) :
    (Xᴴ * X * (Xᴴ * X)).trace = (X * Xᴴ * (X * Xᴴ)).trace := by
  rw [Matrix.mul_assoc, trace_mul_comm Xᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] [Nonempty I] in
/-- The complementary output has the same purity as the erased-reference pair.
Discarding the common survivor then costs at most its dimension. -/
theorem purity_other_le [Nonempty C] (V : Matrix (A × B × C) I ℂ) :
    purity (other V) / Fintype.card C ≤ (erasedRef V * erasedRef V).trace.re := by
  let X := amplitude V
  have h := trace_square_traceOut_le (posSemidef_conjTranspose_mul_self X)
  rw [complementary, ← transpose_mul, trace_transpose, gram_square,
    show exchange X = amplitude (other V) from rfl, amplitude_gram,
    show X = amplitude V from rfl, amplitude_gram] at h
  exact h

variable [DecidableEq A]

/-- Each reference error controls the actual output purity on the other cut,
regardless of the target state on that cut. -/
theorem purity_transfer [Nonempty C] {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hs : σ.trace = 1) :
    purity (other V) / Fintype.card C ≤ purity V / Fintype.card I + err V hσ ^ 2 / 2 := by
  have hd := erasedRef_posSemidef V
  have h := trace_square_sub_le hd.isHermitian (decoupled_posSemidef hσ).isHermitian
    (by rw [erasedRef_trace hV, trace_decoupled, hs])
  rw [trace_square_decoupled] at h
  have hn := trace_square_nonneg ((traceOut_posSemidef hd).isHermitian.sub hσ.isHermitian)
  apply (purity_other_le V).trans
  unfold purity err
  linarith only [h, div_nonneg hn (Nat.cast_nonneg (Fintype.card I))]

/-- Combining both cuts eliminates the second output purity. -/
theorem joint_purity [DecidableEq B] [Nonempty C] {V : Matrix (A × B × C) I ℂ}
    (hV : Vᴴ * V = 1) {σ : Matrix A A ℂ} {τ : Matrix B B ℂ}
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    let q := (Fintype.card C : ℝ) / Fintype.card I
    2 * (1 - q ^ 2) * (purity V / Fintype.card C) ≤
      q * err V hσ ^ 2 + err (other V) hτ ^ 2 := by
  intro q
  have h (x : ℝ) : x / (Fintype.card I : ℝ) = q * (x / Fintype.card C) := by
    unfold q
    field_simp
  have h₁ := purity_transfer hV hσ hs
  have h₂ := purity_transfer (other_isometry hV) hτ ht
  rw [h] at h₁
  rw [other_other, h] at h₂
  have hq : 0 ≤ q := by unfold q; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hq, h₂]

omit [DecidableEq I] [Nonempty I] [DecidableEq A] in
open scoped Classical in
private lemma target_square {D Q T : Matrix A A ℂ} (hd : D.IsHermitian) (hq : Q.PosSemidef)
    (ht : T.IsHermitian) (hd₁ : D.trace = 1) (ht₁ : T.trace = 1)
    (hA : Fintype.card A = 2) {t : ℝ} (he : Q.trace.re = t) :
    (Q * T).trace.re - ((D - T) * (D - T)).trace.re ≤
      (D * D).trace.re / 3 - 1 / 6 + t / 2 + t ^ 2 / 2 := by
  have hi : (1 : Matrix A A ℂ).IsHermitian := PosSemidef.one.isHermitian
  have hr (x : ℝ) : IsSelfAdjoint x := by simp [IsSelfAdjoint]
  let R := Q - (t / 2) • (1 : Matrix A A ℂ)
  have hR : R.IsHermitian := hq.isHermitian.sub (hi.smul (hr _))
  have h₁ := trace_square_nonneg ((hd.sub ht).add (hR.smul (hr (1 / 2))))
  have h₂ := trace_square_nonneg
    ((hd.sub (hi.smul (hr (1 / 2)))).sub (hR.smul (hr (3 / 2))))
  have h₃ := trace_square_le hq
  rw [he] at h₃
  simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_add, trace_sub,
    trace_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul, hd₁, ht₁, he,
    trace_one, hA, Complex.natCast_re, Complex.one_re,
    trace_mul_comm T D, trace_mul_comm D Q, trace_mul_comm T Q] at h₁ h₂ ⊢
  linarith only [h₁, h₂, h₃]

omit [DecidableEq I] [Nonempty I] [DecidableEq A] in
private lemma trace_product_nonneg {D Q : Matrix A A ℂ} (hd : D.PosSemidef)
    (hq : Q.PosSemidef) : 0 ≤ (Q * D).trace.re := by
  obtain ⟨R, hr, h⟩ := root_exists hd
  have h₁ := (hq.conjTranspose_mul_mul_same R).trace_nonneg.1
  rw [hr.isHermitian.eq, Matrix.mul_assoc, trace_mul_comm R, Matrix.mul_assoc, h] at h₁
  exact h₁

omit [DecidableEq I] [Nonempty I] [DecidableEq A] in
private lemma signed_square {D T P Q : Matrix A A ℂ} (hd : D.PosSemidef) (hp : P.PosSemidef)
    (hpq : P * Q = 0) (hq : Q.PosSemidef) (he : D + Q = T + P) :
    ((D - T) * (D - T)).trace.re ≤ P.trace.re ^ 2 + (Q * T).trace.re := by
  have h : D - T = P - Q := sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have hz : (Q * P).trace = 0 := by rw [trace_mul_comm, hpq, trace_zero]
  have h₁ := congrArg (fun H ↦ (Q * H).trace.re) he
  simp only [Matrix.mul_add, trace_add, Complex.add_re, hz, Complex.zero_re] at h₁
  rw [h, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    hpq, trace_zero, hz, sub_zero, zero_sub, sub_neg_eq_add, Complex.add_re]
  linarith only [h₁, trace_square_le hp, trace_product_nonneg hd hq]

/-- A second estimate on the complementary purity from the negative error part.
Only the erased register, the common survivor and the reference have fixed sizes. -/
theorem qubit_transfer {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    (hA : Fintype.card A = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hs : σ.trace = 1) :
    purity (other V) - 8 * purity V / 9 + 1 / 9 ≤ 7 * err V hσ ^ 2 / 12 + err V hσ / 6 := by
  have hn : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hd := erasedRef_posSemidef V
  obtain ⟨P, Q, hp, hq, hpq, he, hm⟩ := Clip.split_difference hd.isHermitian
    (decoupled_posSemidef hσ).isHermitian (by rw [erasedRef_trace hV, trace_decoupled, hs])
  have ht : (traceOut Q).trace.re = err V hσ / 2 := by
    have hz := congrArg Matrix.trace he
    rw [trace_add, trace_add, trace_decoupled, erasedRef_trace hV, hs, add_right_inj] at hz
    rw [trace_traceOut, hz]
    exact hm
  have h₁ := target_square (traceOut_posSemidef hd).isHermitian (traceOut_posSemidef hq)
    hσ.isHermitian (by rw [trace_traceOut, erasedRef_trace hV]) hs hA ht
  have h₂ := signed_square hd hp hpq hq he
  rw [hm, trace_square_decoupled, trace_decoupled_mul] at h₂
  have h₃ := purity_other_le V
  norm_num [hC, hI] at h₂ h₃
  unfold purity err at *
  linarith only [h₁, h₂, h₃]

end TDCSG.Physics.SurplusMemory.JointTail

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailPurifyOverlap
import Mathlib.Tactic

/-!
# Positive and negative parts and a generalized inverse on their common upper bound
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace TDCSG.Physics.SurplusMemory.JointTail.Clip

open MemoryTail

variable {N S : Type*} [Fintype N] [DecidableEq N] [Fintype S] [DecidableEq S]
  {D T U G P : Matrix N N ℂ}

omit [DecidableEq N] in
open scoped Classical in
/-- Hermitian generalized inverse, including the kernel. -/
theorem generalized_inverse (hu : U.IsHermitian) :
    ∃ G : Matrix N N ℂ, G.IsHermitian ∧ U * G * U = U ∧ G * U * G = G := by
  let g := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) hu.eigenvectorUnitary
  let a (i : N) := (hu.eigenvalues i : ℂ)
  let b (i : N) := (a i)⁻¹
  have he : U = g (diagonal a) := hu.spectral_theorem
  refine ⟨g (diagonal b), ?_, ?_, ?_⟩
  · change star (g (diagonal b)) = _
    rw [← map_star]
    congr 1
    ext i j
    by_cases hi : i = j
    · subst j
      simp [b, a]
    · simp [hi, Ne.symm hi]
  · rw [he, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases ha : a i = 0 <;> simp [b, ha]
  · rw [he, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases ha : a i = 0 <;> simp [b, ha]

/-- For equal traces the positive and negative parts of the difference have
the same mass, half the unhalved trace distance. -/
theorem split_difference (hd : D.IsHermitian) (ht : T.IsHermitian) (he : D.trace = T.trace) :
    ∃ P Q : Matrix N N ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ P * Q = 0 ∧
      D + Q = T + P ∧ P.trace.re = traceNorm (hd.sub ht) / 2 := by
  let h := hd.sub ht
  let W := h.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) W
  let a := h.eigenvalues
  let p (i : N) : ℂ := (max (a i) 0 : ℝ)
  let q (i : N) : ℂ := (max (-a i) 0 : ℝ)
  let part (f : N → ℂ) := g (diagonal f)
  have hp (f : N → ℂ) (hf : ∀ i, 0 ≤ f i) : (part f).PosSemidef := by
    unfold part g
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact (posSemidef_diagonal_iff.mpr hf).mul_mul_conjTranspose_same _
  have hm (f : N → ℂ) : (part f).trace.re = ∑ i, (f i).re := by
    unfold part g
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, trace_diagonal, Complex.re_sum]
  have hdif : D - T = part p - part q := by
    calc
      _ = g (diagonal (fun i ↦ (a i : ℂ))) := h.spectral_theorem
      _ = _ := by
        unfold part
        rw [← map_sub, diagonal_sub]
        congr 2
        funext i
        simp only [p, q, ← Complex.ofReal_sub]
        congr 1
        rcases le_total 0 (a i) with hi | hi
        · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
        · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
  refine ⟨part p, part q, hp p (by simp [p]), hp q (by simp [q]), ?_, ?_, ?_⟩
  · unfold part
    rw [← map_mul, diagonal_mul_diagonal]
    have hz : (fun i ↦ p i * q i) = fun _ ↦ 0 := by
      funext i
      rcases le_total 0 (a i) with hi | hi
      · simp [q, max_eq_right (neg_nonpos.mpr hi)]
      · simp [p, max_eq_right hi]
    rw [hz, diagonal_zero, map_zero]
  · have ha := sub_eq_sub_iff_add_eq_add.mp hdif
    exact ha.trans (add_comm _ _)
  · have hmass : (part p).trace.re = (part q).trace.re := by
      have hx := congrArg Matrix.trace hdif
      rw [trace_sub, he, sub_self, trace_sub] at hx
      rw [sub_eq_zero.mp hx.symm]
    have hs : (part p).trace.re + (part q).trace.re = traceNorm h := by
      rw [hm, hm, ← sum_add_distrib, traceNorm]
      apply sum_congr rfl
      intro i _
      change (p i).re + (q i).re = |a i|
      rcases le_total 0 (a i) with hi | hi
      · simp [p, q, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi]
      · simp [p, q, max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi]
    linarith

omit [DecidableEq N] [DecidableEq S] in
open scoped Classical in
/-- The generalized inverse recovers every factor dominated by the upper bound. -/
theorem supported {X : Matrix N S ℂ} (hu : U * G * U = U)
    (hx : (U - X * Xᴴ).PosSemidef) : U * G * X = X := by
  let Z := 1 - U * G
  have hz : Z * U = 0 := by rw [show Z = 1 - U * G from rfl, Matrix.sub_mul,
    Matrix.one_mul, hu, sub_self]
  have he : Z * X * (Z * X)ᴴ = 0 := by
    apply le_antisymm _ (posSemidef_self_mul_conjTranspose _).nonneg
    have h := (hx.mul_mul_conjTranspose_same Z).nonneg
    rw [Matrix.mul_sub, hz, zero_sub, Matrix.neg_mul, neg_nonneg] at h
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using h
  have h := self_mul_conjTranspose_eq_zero.mp he
  rw [show Z = 1 - U * G from rfl, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  exact h.symm

omit [DecidableEq N] in
/-- Inverse compression is a contraction on every dominated factor. -/
theorem compression {X : Matrix N S ℂ} (hg : G.IsHermitian) (hgu : G * U * G = G)
    (hx : (U - X * Xᴴ).PosSemidef) : (1 - Xᴴ * G * X).PosSemidef := by
  let Z := Xᴴ * G * X
  have he : (G * X)ᴴ * (U - X * Xᴴ) * (G * X) = Z - Z * Z := by
    rw [conjTranspose_mul, hg.eq, Matrix.mul_sub, Matrix.sub_mul]
    unfold Z
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G, hgu]
    · simp only [Matrix.mul_assoc]
  have hp := hx.conjTranspose_mul_mul_same (G * X)
  rw [he] at hp
  have hz : Zᴴ = Z := by simp [Z, hg.eq, Matrix.mul_assoc]
  have ha := (posSemidef_self_mul_conjTranspose (1 - Z)).add hp
  rw [conjTranspose_sub, conjTranspose_one, hz] at ha
  rw [show 1 - Xᴴ * G * X = (1 - Z) * (1 - Z) + (Z - Z * Z) by unfold Z; noncomm_ring]
  exact ha

omit [DecidableEq N] in
open scoped Classical in
/-- A positive suboperator dominates its product through the generalized inverse. -/
theorem sandwich (hg : G.IsHermitian) (hgu : G * U * G = G)
    (hp : P.PosSemidef) (hu : (U - P).PosSemidef) : (P - P * G * P).PosSemidef := by
  obtain ⟨R, hr, he⟩ := root_exists hp
  have hu' : (U - R * Rᴴ).PosSemidef := by rw [hr.isHermitian.eq, he]; exact hu
  have ha := (compression hg hgu hu').mul_mul_conjTranspose_same R
  rw [hr.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, he,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, he,
    Matrix.mul_assoc (P * G), he] at ha
  exact ha

omit [DecidableEq N] in
theorem support_positive (h : U * G * U = U) (hp : P.PosSemidef)
    (hu : (U - P).PosSemidef) : U * G * P = P := by
  obtain ⟨R, hr, he⟩ := root_exists hp
  have hu' : (U - R * Rᴴ).PosSemidef := by rw [hr.isHermitian.eq, he]; exact hu
  rw [← he, ← Matrix.mul_assoc, supported h hu']

omit [DecidableEq N] in
private lemma subtract_inverse (hg : G.IsHermitian) (hgu : G * U * G = G)
    (hd : (U - D).PosSemidef) : (G - G * D * G).PosSemidef := by
  have h := hd.mul_mul_conjTranspose_same G
  rw [hg.eq, Matrix.mul_sub, Matrix.sub_mul, hgu] at h
  exact h

omit [DecidableEq N] in
private lemma candidate_contract {X : Matrix N S ℂ} {R : Matrix N N ℂ}
    (hg : G.IsHermitian) (hgu : G * U * G = G) (hX : (U - X * Xᴴ).PosSemidef)
    (hr : R.IsHermitian) (ht : (U - R * R).PosSemidef) :
    (1 - (R * (G * X))ᴴ * (R * (G * X))).PosSemidef := by
  have hp := ((compression hg hgu hX).add
    ((subtract_inverse hg hgu ht).conjTranspose_mul_mul_same X))
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] at hp
  simpa only [conjTranspose_mul, hg.eq, hr.eq, Matrix.mul_assoc] using hp

omit [DecidableEq N] [DecidableEq S] in
private lemma loss_bound {X : Matrix N S ℂ}
    (hg : G.IsHermitian) (hgu : G * U * G = G) (hx : (U - X * Xᴴ).PosSemidef)
    (hp : P.PosSemidef) (hu : (U - P).PosSemidef) :
    pairing (P * (G * X)) (P * (G * X)) ≤ P.trace.re := by
  have h := ((sandwich hg hgu hp hu).add
    ((subtract_inverse hg hgu hx).mul_mul_conjTranspose_same P))
  rw [hp.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] at h
  have ht := h.trace_nonneg.1
  rw [trace_sub, Complex.sub_re] at ht
  simpa only [pairing, conjTranspose_mul, hp.isHermitian.eq, hg.eq, Matrix.mul_assoc] using
    sub_nonneg.mp ht

omit [DecidableEq N] [DecidableEq S] in
private lemma loss_exact {X : Matrix N S ℂ} {Q : Matrix N N ℂ} (hg : G.IsHermitian)
    (hug : U * G * U = U) (hp : P.PosSemidef) (hu : (U - P).PosSemidef)
    (hx : X * Xᴴ + Q = U) (hpq : P * Q = 0) :
    pairing X (P * (G * X)) = P.trace.re := by
  have he : (Q * G * P).trace = 0 := by rw [trace_mul_cycle, hpq, Matrix.zero_mul, trace_zero]
  have ha : X * Xᴴ = U - Q := eq_sub_iff_add_eq.mpr hx
  rw [pairing, conjTranspose_mul, conjTranspose_mul, hg.eq, hp.isHermitian.eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.sub_mul,
    Matrix.sub_mul, support_positive hug hp hu, trace_sub, he, sub_zero]

/-- One comparison attains overlap `1 - d` while its squared norm is at most
`1 - d`, where `d` is the half trace error. -/
theorem comparison {X : Matrix N S ℂ} {R : Matrix N N ℂ} (ht : T.PosSemidef)
    (hr : R.IsHermitian) (hsq : R * R = T) (ht₁ : T.trace = 1) (hx₁ : (X * Xᴴ).trace = 1) :
    let d := traceNorm ((posSemidef_self_mul_conjTranspose X).isHermitian.sub ht.isHermitian) / 2
    ∃ C : Matrix N S ℂ, (1 - Cᴴ * C).PosSemidef ∧
      pairing X (R * C) = 1 - d ∧ pairing (R * C) (R * C) ≤ 1 - d := by
  intro d
  have hd := posSemidef_self_mul_conjTranspose X
  obtain ⟨P, Q, hp, hq, hpq, he, hm⟩ := split_difference hd.isHermitian ht.isHermitian
    (hx₁.trans ht₁.symm)
  let U := T + P
  have hu : (U - P).PosSemidef := by simp [U, ht]
  have ht' : (U - R * R).PosSemidef := by simp [U, hsq, hp]
  have hx : (U - X * Xᴴ).PosSemidef := by simp [U, ← he, hq]
  obtain ⟨G, hg, hug, hgu⟩ := generalized_inverse (ht.add hp).isHermitian
  let L := P * (G * X)
  have hl : pairing X L = d := (loss_exact hg hug hp hu he hpq).trans hm
  have hn : pairing L L ≤ d := (loss_bound hg hgu hx hp hu).trans_eq hm
  refine ⟨R * (G * X), candidate_contract hg hgu hx hr ht', ?_⟩
  have hy : R * (R * (G * X)) = X - L := by
    apply eq_sub_iff_add_eq.mpr
    rw [← Matrix.mul_assoc, hsq, show L = _ from rfl, ← Matrix.add_mul, ← Matrix.mul_assoc,
      supported hug hx]
  have h₁ : pairing X X = 1 := by rw [pairing, hx₁, Complex.one_re]
  have hs (A B C : Matrix N S ℂ) : pairing A (B - C) = pairing A B - pairing A C := by
    simp [pairing, Matrix.mul_sub]
  rw [hy, hs, h₁, hl]
  refine ⟨rfl, ?_⟩
  have hl' : pairing L X = d := (pairing_comm _ _).trans hl
  rw [hs, pairing_comm (X - L) X, hs, pairing_comm (X - L) L, hs, hl, hl', h₁]
  linarith only [hn]

end TDCSG.Physics.SurplusMemory.JointTail.Clip

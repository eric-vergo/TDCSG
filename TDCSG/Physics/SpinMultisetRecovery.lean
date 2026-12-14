/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinMultiset
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

/-!
# Inverting the signed transfer product at one cut

The dual number `1 + ε` on the outer block records the first derivative in
the visit weight. Use the product of the transfer readouts at `X` and `-X`
to retain only physical periods. The first differing elementary symmetric
functions give a triangular system with diagonal entries `2` and `2p`,
up to powers of the parity sign.
-/

@[expose] public section

noncomputable section

open Polynomial DualNumber TrivSqZeroExt

namespace TDCSG.Physics.SpinMultiset

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma cX : constantCoeff (X : S[X]) = 0 := by simp

private lemma cC (x : S) : constantCoeff (C x) = x := by simp

/-- The constant term of the second column is `(0,c)`. -/
private def Leads (H : Mat S[X]) (c : S) : Prop :=
  constantCoeff (H 0 1) = 0 ∧ constantCoeff (H 1 1) = c

private lemma Leads.mul {A B : Mat S[X]} {a b : S} (ha : Leads A a) (hb : Leads B b) :
    Leads (A * B) (a * b) := by
  simp [-constantCoeff_apply, Leads, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]

private lemma Leads.add {A B : Mat S[X]} {a b : S} (ha : Leads A a) (hb : Leads B b) :
    Leads (A + B) (a + b) := by
  simp [-constantCoeff_apply, Leads, ha.1, ha.2, hb.1, hb.2]

private lemma Leads.pow {A : Mat S[X]} (ha : Leads A 1) (j : ℕ) :
    Leads (A ^ j) 1 := by
  induction j with
  | zero => simp [Leads]
  | succ j ih => rw [pow_succ]; simpa using ih.mul ha

private lemma leads_sum (A : Mat S[X]) (ha : Leads A 1) (m : ℕ) (c : ℕ → S[X]) :
    Leads (∑ j ∈ Finset.range (m + 1), c j • A ^ (m - j))
      (∑ j ∈ Finset.range (m + 1), constantCoeff (c j)) := by
  constructor
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
      (ha.pow _).1, mul_zero, Finset.sum_const_zero]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
      (ha.pow _).2, mul_one]

/-- Block evaluated with a shift of order two in the spectral variable. -/
def side (f : R →+* S) (A : Mat S[X]) (t : S) (u : Multiset R) : Mat S[X] :=
  block (C.comp f) A (C t * X ^ 2) u

private lemma side_eq (f : R →+* S) (A : Mat S[X]) (t : S) (u : Multiset R) :
    side f A t u =
      ∑ j ∈ Finset.range (u.card + 1),
        (X ^ (2 * j) * C (f (u.esymm j) * t ^ j)) • A ^ (u.card - j) := by
  unfold side block
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RingHom.comp_apply, map_mul, map_pow, pow_mul, mul_pow]
  congr 1
  ring

private lemma leads_side (f : R →+* S) {A : Mat S[X]} (ha : Leads A 1)
    (t : S) (u : Multiset R) : Leads (side f A t u) 1 := by
  rw [side_eq]
  have h := leads_sum A ha u.card (fun j ↦ X ^ (2 * j) * C (f (u.esymm j) * t ^ j))
  rw [Finset.sum_eq_single_of_mem
    (f := fun j ↦ constantCoeff (X ^ (2 * j) * C (f (u.esymm j) * t ^ j)))
    0 (Finset.mem_range.mpr (Nat.succ_pos _))] at h
  · simpa using h
  · intro j _ hj
    simp [-constantCoeff_apply, cX, hj]

/-- Remove the common initial symmetric functions before evaluating at zero. -/
private lemma side_diff (f : R →+* S) {A : Mat S[X]} (ha : Leads A 1) (t : S)
    {u v : Multiset R} (h : u.card = v.card) (p : ℕ)
    (he : ∀ j < p, u.esymm j = v.esymm j) :
    ∃ D : Mat S[X], side f A t u - side f A t v = (X : S[X]) ^ (2 * p) • D ∧
      Leads D (f (u.esymm p - v.esymm p) * t ^ p) := by
  let c (j : ℕ) : S[X] := X ^ (2 * (j - p)) * C (f (u.esymm j - v.esymm j) * t ^ j)
  refine ⟨∑ j ∈ Finset.range (u.card + 1), c j • A ^ (u.card - j), ?_, ?_⟩
  swap
  · have hD := leads_sum A ha u.card c
    rw [Finset.sum_eq_single (f := fun j ↦ constantCoeff (c j)) p] at hD
    · simpa [-constantCoeff_apply, cC, c] using hD
    · intro j _ hj
      rcases hj.lt_or_gt with hlt | hgt
      · simp [c, he j hlt]
      · simp [-constantCoeff_apply, cX, c, Nat.sub_ne_zero_of_lt hgt]
    · intro hp
      have hp' : u.card < p := by simp at hp; omega
      simp [c, Multiset.esymm_of_card_lt hp', Multiset.esymm_of_card_lt (h ▸ hp' : v.card < p)]
  rw [side_eq, side_eq, ← h, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_smul, smul_smul]
  by_cases hj : j < p
  · simp [c, he j hj]
  · dsimp [c]
    rw [← mul_assoc, ← pow_add, show 2 * p + 2 * (j - p) = 2 * j by omega]
    simp only [map_mul, map_sub]
    congr 1
    ring


/-- Closing row `(l(1+c z),1-d z)` applied to the second column. -/
def close (z : S[X]) (l c d : S) (A : Mat S[X]) : S[X] :=
  C l * (1 + C c * z) * A 0 1 + (1 - C d * z) * A 1 1

/-- Full half-step polynomial. Use `z = X` or `-X`. The shifts use `z² = X²`. -/
def half (f : R →+* S) (z : S[X]) (σ y l c d : S) (u v : Multiset R) : S[X] :=
  close z l c d
    (side f (pair z (C σ) 1 0 0) (-σ) v * side f (pair z (C σ) (C y) 0 0) (-σ * y) u)

private lemma leads_pair {z : S[X]} (hz : constantCoeff z = 0) (σ y : S[X]) :
    Leads (pair z σ y 0 0) 1 := by
  simp [-constantCoeff_apply, Leads, pair, hz]

private lemma leads_close {z : S[X]} (hz : constantCoeff z = 0)
    (l c d : S) {A : Mat S[X]} {a : S} (ha : Leads A a) :
    constantCoeff (close z l c d A) = a := by
  simp [-constantCoeff_apply, close, hz, ha.1, ha.2]

private lemma half_zero (f : R →+* S) {z : S[X]} (hz : constantCoeff z = 0)
    (σ y l c d : S) (u v : Multiset R) :
    constantCoeff (half f z σ y l c d u v) = 1 := by
  unfold half
  exact (leads_close hz _ _ _ ((leads_side f (leads_pair hz _ _) _ _).mul
    (leads_side f (leads_pair hz _ _) _ _))).trans (one_mul _)

private lemma half_diff (f : R →+* S) {z : S[X]} (hz : constantCoeff z = 0)
    (σ y l c d : S) {u v u' v' : Multiset R} (hu : u.card = u'.card)
    (hv : v.card = v'.card) (p : ℕ)
    (he : ∀ j < p, u.esymm j = u'.esymm j ∧ v.esymm j = v'.esymm j) :
    ∃ D : S[X], half f z σ y l c d u v - half f z σ y l c d u' v' = X ^ (2 * p) * D ∧
      constantCoeff D = (-σ) ^ p *
        (f (u.esymm p - u'.esymm p) * y ^ p + f (v.esymm p - v'.esymm p)) := by
  let A := pair z (C σ) (C y) 0 0
  let B := pair z (C σ) 1 0 0
  have ha : Leads A 1 := leads_pair hz _ _
  have hb : Leads B 1 := leads_pair hz _ _
  obtain ⟨U, hU, hU0⟩ := side_diff f ha (-σ * y) hu p fun j hj ↦ (he j hj).1
  obtain ⟨V, hV, hV0⟩ := side_diff f hb (-σ) hv p fun j hj ↦ (he j hj).2
  let D := side f B (-σ) v * U + V * side f A (-σ * y) u'
  refine ⟨close z l c d D, ?_, ?_⟩
  · have h : side f B (-σ) v * side f A (-σ * y) u -
        side f B (-σ) v' * side f A (-σ * y) u' = (X : S[X]) ^ (2 * p) • D := by
      unfold D
      rw [smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, ← hU, ← hV, mul_sub, sub_mul,
        sub_add_sub_cancel]
    have hclose : ∀ E F : Mat S[X], close z l c d E - close z l c d F =
        close z l c d (E - F) := by
      intro E F
      simp only [close, Matrix.sub_apply]
      ring
    unfold half
    rw [hclose, h]
    simp only [close, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [leads_close hz _ _ _ (((leads_side f hb (-σ) v).mul hU0).add
      (hV0.mul (leads_side f ha (-σ * y) u'))), mul_pow]
    ring


/-- Two physical observables in one polynomial. At degree `2*p` the two
components record the determinant coefficient and its marked derivative. -/
def physical (σ l c d : R) (u v : Multiset R) : (DualNumber R)[X] :=
  let f := inlHom R R
  half f X (f σ) (1 + ε) (f l) (f c) (f d) u v *
    half f (-X) (f σ) (1 + ε) (f l) (f c) (f d) u v

/-- Exact contribution at the first unresolved degree. -/
theorem physical_diff (σ l c d : R) {u v u' v' : Multiset R} (hu : u.card = u'.card)
    (hv : v.card = v'.card) (p : ℕ)
    (he : ∀ j < p, u.esymm j = u'.esymm j ∧ v.esymm j = v'.esymm j) :
    let f := inlHom R R
    (physical σ l c d u v - physical σ l c d u' v').coeff (2 * p) =
      2 * (-f σ) ^ p * (f (u.esymm p - u'.esymm p) * (1 + ε) ^ p +
        f (v.esymm p - v'.esymm p)) := by
  let f := inlHom R R
  let F := fun z ↦ half f z (f σ) (1 + ε) (f l) (f c) (f d)
  have hz : constantCoeff (-X : (DualNumber R)[X]) = 0 := by simp
  obtain ⟨P, hP, hP0⟩ := half_diff f cX (f σ) (1 + ε) (f l) (f c) (f d) hu hv p he
  obtain ⟨Q, hQ, hQ0⟩ := half_diff f hz (f σ) (1 + ε) (f l) (f c) (f d) hu hv p he
  have h : physical σ l c d u v - physical σ l c d u' v' =
      X ^ (2 * p) * (P * F (-X) u v + F X u' v' * Q) := by
    unfold physical F
    dsimp only
    rw [mul_add, ← mul_assoc, mul_left_comm (X ^ _) _ Q, ← hP, ← hQ]
    ring
  dsimp only
  rw [h, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, ← constantCoeff_apply,
    map_add, map_mul, map_mul, hP0, hQ0]
  unfold F
  rw [half_zero f hz, half_zero f cX]
  ring

private lemma separate [IsDomain R] [CharZero R] {σ : R} (hs : σ ≠ 0)
    {p : ℕ} (hp : 0 < p) (a b : R)
    (h : 2 * (-(inlHom R R) σ) ^ p *
      ((inlHom R R) a * (1 + ε) ^ p + (inlHom R R) b) = 0) :
    a = 0 ∧ b = 0 := by
  rw [show (2 : DualNumber R) = (inlHom R R) 2 by rw [map_ofNat]] at h
  have hfst := congrArg TrivSqZeroExt.fst h
  have hsnd := congrArg TrivSqZeroExt.snd h
  have ha : a = 0 := by simpa [TrivSqZeroExt.snd_pow, hs, Nat.ne_of_gt hp] using hsnd
  exact ⟨ha, by simpa [ha, hs] using hfst⟩

/-- At most `k` entries differ from the standard side count. -/
def Sparse (k : ℕ) (u : Multiset R) : Prop := by
  classical
  exact (u.filter (· ≠ 0)).card ≤ k

private lemma filter_esymm [DecidableEq R] (u : Multiset R) (j : ℕ) :
    (u.filter (· ≠ 0)).esymm j = u.esymm j := by
  induction u using Multiset.induction_on generalizing j with
  | empty => simp
  | cons a u ih =>
    cases j with
    | zero => simp
    | succ j =>
      by_cases ha : a = 0
      · simp [ha, esymm_cons, ih]
      · simp [ha, esymm_cons, ih]

private lemma eq_of_sparse [IsDomain R] {k : ℕ} {u v : Multiset R}
    (hc : u.card = v.card) (hu : Sparse k u) (hv : Sparse k v)
    (he : ∀ j ≤ k, u.esymm j = v.esymm j) : u = v := by
  classical
  have h : ∀ j, u.esymm j = v.esymm j := by
    intro j
    rcases le_or_gt j k with hj | hj
    · exact he j hj
    · rw [← filter_esymm, ← filter_esymm v, Multiset.esymm_of_card_lt (lt_of_le_of_lt hu hj),
        Multiset.esymm_of_card_lt (lt_of_le_of_lt hv hj)]
  rw [← roots_multiset_prod_X_sub_C u, ← roots_multiset_prod_X_sub_C v,
    Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc]
  simp_rw [h]

/-- At fixed block sizes and fixed endpoint, the first `k` physical coefficients
with one visit derivative recover both multisets if each has at most `k`
nonzero weights. This includes the empty cut and the empty grid. -/
theorem physical_iff [IsDomain R] [CharZero R] (σ l c d : R) (hs : σ ≠ 0)
    {u v u' v' : Multiset R} (hu : u.card = u'.card) (hv : v.card = v'.card)
    (k : ℕ) (hx : Sparse k u) (hy : Sparse k v) (hx' : Sparse k u') (hy' : Sparse k v') :
    (∀ p, 1 ≤ p → p ≤ k →
      (physical σ l c d u v).coeff (2 * p) = (physical σ l c d u' v').coeff (2 * p)) ↔
    u = u' ∧ v = v' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have he : ∀ p ≤ k, u.esymm p = u'.esymm p ∧ v.esymm p = v'.esymm p := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro hp
      rcases p.eq_zero_or_pos with rfl | hp'
      · simp
      have hd := physical_diff σ l c d hu hv p fun j hj ↦ ih j hj (hj.le.trans hp)
      rw [coeff_sub, h p hp' hp, sub_self] at hd
      exact ⟨sub_eq_zero.mp (separate hs hp' _ _ hd.symm).1,
        sub_eq_zero.mp (separate hs hp' _ _ hd.symm).2⟩
  exact ⟨eq_of_sparse hu hx hx' fun j hj ↦ (he j hj).1,
    eq_of_sparse hv hy hy' fun j hj ↦ (he j hj).2⟩

end TDCSG.Physics.SpinMultiset

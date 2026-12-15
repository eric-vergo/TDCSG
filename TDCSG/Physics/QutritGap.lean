/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritGapPurity
import Mathlib.Tactic

/-!
# A quantitative two-erasure gap for a qutrit in three qubits
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {A B C I S : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype S]
  [DecidableEq A] [DecidableEq I] [Nonempty I]

open Polynomial in
private lemma product_eigenvalue_ge {σ : Matrix A A ℂ} (hσ : σ.PosSemidef)
    {r : ℝ} (hr : ∀ a, r ≤ hσ.isHermitian.eigenvalues a) (i : Fin (Fintype.card (A × I))) :
    r / Fintype.card I ≤ (decoupled_posSemidef (I := I) hσ).isHermitian.eigenvalues₀ i := by
  let h := (decoupled_posSemidef (I := I) hσ).isHermitian
  have he : (h.eigenvalues₀ i : ℂ) ∈ (decoupled (I := I) σ).charpoly.roots := by
    rw [h.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map.mpr ⟨i, mem_univ_val i, rfl⟩
  rw [charpoly_product hσ, charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)] at he
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.mem_map] at he
  obtain ⟨j, _, hj⟩ := he
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_inj, ← div_eq_mul_inv] at hj
  exact (div_le_div_of_nonneg_right (hr j.1) (by positivity)).trans_eq hj

private lemma tail_card (n s : ℕ) :
    #{i : Fin n | s ≤ i.val} = n - s := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin n ↦ i.val < s)
  simp only [Fin.card_filter_val_lt, not_lt, card_univ, Fintype.card_fin] at h
  omega

/-- Every missing survivor dimension costs twice the smallest product eigenvalue. -/
theorem rank_min_bound {V : Matrix (A × S) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hs : σ.trace = 1)
    {r : ℝ} (hr : ∀ a, r ≤ hσ.isHermitian.eigenvalues a) :
    2 * (↑(Fintype.card A * Fintype.card I - Fintype.card S) : ℝ) *
        (r / Fintype.card I) ≤ err V hσ := by
  apply le_trans _ (erasedRef_two_mul_spectralTail V hV (decoupled_posSemidef hσ)
    (by rw [trace_decoupled, hs]))
  rw [mul_assoc, ← Fintype.card_prod, ← tail_card, ← nsmul_eq_mul, ← sum_const]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ ↦ product_eigenvalue_ge hσ hr i) (by norm_num)

omit [DecidableEq I] [Nonempty I] in
private lemma trace_rotate (U : unitaryGroup A ℂ) (D : Matrix A A ℂ) :
    ((U : Matrix A A ℂ)ᴴ * D * U).trace = D.trace := by
  change (star U * D * U : Matrix A A ℂ).trace = _
  rw [trace_mul_cycle, Unitary.coe_mul_star_self, Matrix.one_mul]

omit [DecidableEq I] [Nonempty I] [DecidableEq A] in
private lemma diag_le_trace {P : Matrix A A ℂ} (hp : P.PosSemidef) (a : A) :
    (P a a).re ≤ P.trace.re := by
  simp only [trace, diag_apply, Complex.re_sum]
  exact single_le_sum (f := fun i ↦ (P i i).re) (fun i _ ↦ (hp.diag_nonneg (i := i)).1)
    (mem_univ a)

/-- A ray in the target eigenbasis sees at most its target mass plus half the trace error. -/
theorem erased_ray_le {V : Matrix (A × S) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hs : σ.trace = 1) (a : A) :
    let U := (hσ.isHermitian.eigenvectorUnitary : Matrix A A ℂ)
    ((Uᴴ * traceOut (erasedRef V) * U) a a).re ≤
      hσ.isHermitian.eigenvalues a + err V hσ / 2 := by
  intro U
  obtain ⟨P, Q, hp, hq, _, he, hm⟩ := Clip.split_difference (erasedRef_posSemidef V).isHermitian
    (decoupled_posSemidef hσ).isHermitian (by rw [erasedRef_trace hV, trace_decoupled, hs])
  have hx := congrArg (fun D ↦ ((Uᴴ * traceOut D * U) a a).re) he
  simp only [traceOut_add, traceOut_decoupled, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_apply, Complex.add_re, U, diagonalize, diagonal_apply_eq, Complex.ofReal_re] at hx
  have hb := diag_le_trace ((traceOut_posSemidef hp).conjTranspose_mul_mul_same U) a
  rw [show U = _ from rfl, trace_rotate, trace_traceOut, hm] at hb
  have hn := (((traceOut_posSemidef hq).conjTranspose_mul_mul_same U).diag_nonneg (i := a)).1
  rw [Complex.zero_re] at hn
  unfold U at hb hn
  unfold err U
  linarith only [hx, hb, hn]

omit [DecidableEq I] [Nonempty I] [DecidableEq A] in
private lemma square_diag_le {D : Matrix A A ℂ} (hd : D.IsHermitian) (a : A) :
    (D a a).re ^ 2 ≤ ((D * D) a a).re := by
  rw [show D * D = Dᴴ * D by rw [hd.eq]]
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  apply le_trans _ (single_le_sum (f := fun i ↦
    (D i a).re * (D i a).re - -(D i a).im * (D i a).im)
    (fun i _ ↦ by nlinarith [sq_nonneg (D i a).re, sq_nonneg (D i a).im]) (mem_univ a))
  nlinarith [sq_nonneg (D a a).im]

omit [DecidableEq I] [Nonempty I] [DecidableEq A] in
private lemma qubit_diag {D : Matrix A A ℂ} (hd : D.IsHermitian) (ht : D.trace = 1)
    (hA : Fintype.card A = 2) (a : A) :
    (D a a).re ^ 2 + (1 - (D a a).re) ^ 2 ≤ (D * D).trace.re := by
  classical
  obtain ⟨b, hba, hab⟩ : ∃ b, a ≠ b ∧ (univ : Finset A) = {a, b} := by
    obtain ⟨i, j, hij, h⟩ := card_eq_two.mp ((card_univ (α := A)).trans hA)
    have ha := mem_univ a
    rw [h, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨j, hij, h⟩
    · exact ⟨i, hij.symm, h.trans (pair_comm _ _)⟩
  have h : (D b b).re = 1 - (D a a).re := by
    simp only [trace, hab, sum_pair hba, diag_apply] at ht
    rw [← Complex.one_re, ← Complex.sub_re, ← ht, add_sub_cancel_left]
  rw [← h]
  simp only [trace, hab, sum_pair hba, diag_apply, Complex.add_re]
  exact add_le_add (square_diag_le hd a) (square_diag_le hd b)

omit [DecidableEq I] [Nonempty I] in
private lemma rotate_square (U : unitaryGroup A ℂ) (D : Matrix A A ℂ) :
    let M := (U : Matrix A A ℂ)ᴴ * D * U
    (M * M).trace = (D * D).trace := by
  have h : (U : Matrix A A ℂ) * (U : Matrix A A ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  dsimp only
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix A A ℂ),
    ← Matrix.mul_assoc (U : Matrix A A ℂ), h, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ D D, trace_rotate]

/-- In the four-survivor qutrit cut, small error forces high purity of the
actual erased qubit, even when the target is mixed. -/
theorem qubit_purity {V : Matrix (A × S) I ℂ} (hV : Vᴴ * V = 1)
    (hA : Fintype.card A = 2) (hS : Fintype.card S = 4) (hI : Fintype.card I = 3)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hs : σ.trace = 1) (he : err V hσ ≤ 2 / 5) :
    1 - 5 * err V hσ / 2 + 25 * err V hσ ^ 2 / 8 ≤ purity V := by
  have hn : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, _, ha⟩ := exists_min_image univ hσ.isHermitian.eigenvalues univ_nonempty
  have h := rank_min_bound hV hσ hs (fun b ↦ ha b (mem_univ b))
  norm_num [hA, hS, hI] at h
  let D := traceOut (erasedRef V)
  let U := hσ.isHermitian.eigenvectorUnitary
  let M := (U : Matrix A A ℂ)ᴴ * D * U
  have hM : M.PosSemidef :=
    (traceOut_posSemidef (erasedRef_posSemidef V)).conjTranspose_mul_mul_same _
  have ht : M.trace = 1 := by rw [show M = _ from rfl, trace_rotate, show D = _ from rfl,
    trace_traceOut, erasedRef_trace hV]
  have hb := qubit_diag hM.isHermitian ht hA a
  have hh : (M * M).trace = (D * D).trace := rotate_square U D
  rw [hh] at hb
  have hm : (M a a).re ≤ hσ.isHermitian.eigenvalues a + err V hσ / 2 :=
    erased_ray_le hV hσ hs a
  have hp : (M a a).re ≤ 5 * err V hσ / 4 := by linarith only [h, hm]
  have hq : 5 * err V hσ / 4 ≤ 1 / 2 := by linarith only [he]
  change _ ≤ (D * D).trace.re
  nlinarith only [hb, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (hp.trans hq)),
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

variable [DecidableEq B] {V : Matrix (A × B × C) I ℂ} {σ : Matrix A A ℂ} {τ : Matrix B B ℂ}

/-- A small error on the first cut forces a quantitative error on the second. -/
theorem qutrit_tradeoff (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1)
    (he : err V hσ ≤ 2 / 5) :
    5 / 9 - 25 * err V hσ / 18 + 77 * err V hσ ^ 2 / 72 ≤ err (other V) hτ ^ 2 := by
  have hn : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have ha := qubit_purity hV hA (by simp [hB, hC]) hI hσ hs he
  have hb := joint_purity hV hσ hτ hs ht
  norm_num [hC, hI] at hb
  linarith only [ha, hb]

omit [DecidableEq B] in
private lemma err_nonneg (V : Matrix (A × S) I ℂ) (hσ : σ.PosSemidef) :
    0 ≤ err V hσ := sum_nonneg fun _ _ ↦ abs_nonneg _

omit [DecidableEq A] [DecidableEq B] in
private lemma half_purity (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2) :
    1 / 2 ≤ purity V := by
  have hn : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := hn
  have hd := traceOut_posSemidef (erasedRef_posSemidef V)
  have h := qubit_diag hd.isHermitian (by rw [trace_traceOut, erasedRef_trace hV]) hA a
  unfold purity
  nlinarith only [h, sq_nonneg (((traceOut (erasedRef V)) a a).re - 1 / 2)]

/-- Combining the two different purity transfers keeps a linear term in the
second error and a quadratic term in the first. -/
theorem qutrit_joint (hV : Vᴴ * V = 1) (hB : Fintype.card B = 2) (hC : Fintype.card C = 2)
    (hI : Fintype.card I = 3) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) :
    11 * purity V / 27 + 1 / 9 ≤
      8 * err V hσ ^ 2 / 9 + 7 * err (other V) hτ ^ 2 / 12 + err (other V) hτ / 6 := by
  have hn : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have h₁ := purity_transfer hV hσ hs
  norm_num [hC, hI] at h₁
  have h₂ := qubit_transfer (other_isometry hV) hB hC hI hτ ht
  rw [other_other] at h₂
  linarith only [h₁, h₂]

private lemma root_bounds :
    81 / 100 < (Real.sqrt 401 - 3) / 21 ∧ (Real.sqrt 401 - 3) / 21 < 41 / 50 := by
  have h₁ : 2001 / 100 < Real.sqrt 401 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h₂ : Real.sqrt 401 < 1011 / 50 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith only [h₁, h₂]

private lemma combine {x y a : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 1 / 2 ≤ a)
    (hs : x ≤ 2 / 5 → 1 - 5 * x / 2 + 25 * x ^ 2 / 8 ≤ a)
    (h : 11 * a / 27 + 1 / 9 ≤ 8 * x ^ 2 / 9 + 7 * y ^ 2 / 12 + y / 6) :
    (Real.sqrt 401 - 3) / 21 ≤ x + y := by
  let u := (Real.sqrt 401 - 3) / 21
  have he : 7 * u ^ 2 / 12 + u / 6 = 14 / 27 := by
    unfold u
    linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 401 by norm_num)]
  have hu : 81 / 100 < u ∧ u < 41 / 50 := root_bounds
  by_contra! hh
  have hy : y < u - x := lt_sub_iff_add_lt.mpr (by rwa [add_comm])
  have hy₂ : y ^ 2 ≤ (u - x) ^ 2 := pow_le_pow_left₀ (hx.trans hxy) hy.le _
  have hm := mul_le_mul_of_nonneg_right hu.1.le hx
  rcases le_total x (2 / 5) with hsx | hl
  · linarith only [h, he, hy, hy₂, hm, hx, hs hsx, mul_nonneg hx (sub_nonneg.mpr hsx)]
  · have hhx : x ≤ 41 / 100 := by linarith only [hy, hu.2, hxy]
    linarith only [h, he, hy, hy₂, hm, ha, hl, hhx,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hhx)]

/-- Combined unhalved trace error for one qutrit encoder into three qubits and
two arbitrary erased target states. -/
theorem qutrit_root (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    (Real.sqrt 401 - 3) / 21 ≤ err V hσ + err (other V) hτ := by
  rcases le_total (err V hσ) (err (other V) hτ) with h | h
  · exact combine (err_nonneg _ _) h (half_purity hV hA)
      (qubit_purity hV hA (by simp [hB, hC]) hI hσ hs)
      (qutrit_joint hV hB hC hI hσ hτ hs ht)
  · rw [add_comm]
    have hW := other_isometry hV
    exact combine (err_nonneg _ _) h (half_purity hW hB)
      (qubit_purity hW hB (by simp [hA, hC]) hI hτ ht)
      (qutrit_joint hW hA hC hI hτ hσ ht hs)

/-- A rational lower bound strictly larger than four fifths. -/
theorem qutrit_gap (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    81 / 100 < err V hσ + err (other V) hτ :=
  root_bounds.1.trans_le (qutrit_root hV hA hB hC hI hσ hτ hs ht)

/-- A square-root lower bound for comparison with the single-cut tradeoff. -/
theorem qutrit_bound (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    Real.sqrt 5 / 3 ≤ err V hσ + err (other V) hτ := by
  have h : Real.sqrt 5 ≤ 12 / 5 := by rw [Real.sqrt_le_iff]; norm_num
  linarith only [h, qutrit_gap hV hA hB hC hI hσ hτ hs ht]

/-- In particular the weak two-ray bound cannot be attained. -/
theorem qutrit_strict (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    2 / 3 < err V hσ + err (other V) hτ := by
  apply lt_of_lt_of_le _ (qutrit_bound hV hA hB hC hI hσ hτ hs ht)
  exact div_lt_div_of_pos_right (by rw [Real.lt_sqrt (by norm_num)]; norm_num) (by norm_num)

end TDCSG.Physics.SurplusMemory.JointTail

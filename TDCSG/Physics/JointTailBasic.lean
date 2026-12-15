/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ReflectionCostTest
import Mathlib.Tactic

/-!
# Measuring one erased register while keeping the other erased marginal
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Diagonalize a Hermitian matrix in its own eigenbasis. -/
theorem diagonalize {D : Matrix N N ℂ} (hD : D.IsHermitian) :
    (hD.eigenvectorUnitary : Matrix N N ℂ)ᴴ * D * hD.eigenvectorUnitary =
    diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) := by
  simpa only [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Function.comp_def] using! hD.conjStarAlgAut_star_eigenvectorUnitary

private lemma trace_rotated (U : unitaryGroup N ℂ) (D : Matrix N N ℂ) :
    (∑ i, (((U : Matrix N N ℂ)ᴴ * D * U) i i).re) = D.trace.re := by
  rw [← Complex.re_sum]
  change ((star U * D * U : Matrix N N ℂ).trace).re = _
  rw [trace_mul_cycle, Unitary.coe_mul_star_self, one_mul]

private lemma measured_mass {D T : Matrix N N ℂ} (hD : D.IsHermitian) (hT : T.IsHermitian)
    (ht : D.trace = T.trace) (U : unitaryGroup N ℂ) (J : Finset N) :
    2 * ((∑ i ∈ J, (((U : Matrix N N ℂ)ᴴ * T * U) i i).re) -
      ∑ i ∈ J, (((U : Matrix N N ℂ)ᴴ * D * U) i i).re) ≤ traceNorm (hD.sub hT) := by
  let f := fun i ↦ (((U : Matrix N N ℂ)ᴴ * (D - T) * U) i i).re
  have hz : ∑ i ∈ J, f i + ∑ i ∈ Jᶜ, f i = 0 := by
    rw [sum_add_sum_compl, trace_rotated U (D - T)]
    simp [ht]
  have he : 2 * (-(∑ i ∈ J, f i)) ≤ traceNorm (hD.sub hT) := by
    apply le_trans _ (ReflectionCost.sum_abs_diag_le (hD.sub hT) U)
    change _ ≤ ∑ i, |f i|
    rw [← sum_add_sum_compl J]
    have h₁ := sum_le_sum (s := J) (fun i _ ↦ neg_le_abs (f i))
    rw [sum_neg_distrib] at h₁
    linarith [sum_le_sum (s := Jᶜ) (fun i _ ↦ le_abs_self (f i))]
  simpa only [f, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re, sum_sub_distrib,
    neg_sub] using he

/-- A substate of rank at most `s` can draw at most the leading `s` target eigenvalues
plus half the unhalved error of the full normalized state. -/
theorem substate_bound {S D T : Matrix N N ℂ} (hS : S.IsHermitian) (hD : D.IsHermitian)
    (hT : T.PosSemidef) (hp : (D - S).PosSemidef) (hd : D.trace = 1) (ht : T.trace = 1)
    {s : ℕ} (hr : S.rank ≤ s) :
    2 * (S.trace.re + spectralTail hT.isHermitian s - 1) ≤ traceNorm (hD.sub hT.isHermitian) := by
  let h := hS.sub hT.isHermitian
  let U := h.eigenvectorUnitary
  let m (X : Matrix N N ℂ) (i : N) := (((U : Matrix N N ℂ)ᴴ * X * U) i i).re
  have he (i : N) : |h.eigenvalues i| ≤ |m (D - T) i| + m (D - S) i := by
    have h₀ : 0 ≤ m (D - S) i := (hp.conjTranspose_mul_mul_same (U : Matrix N N ℂ)
      |>.diag_nonneg (i := i)) |>.1
    have h₁ : m (S - T) i = h.eigenvalues i := by
      simp only [m, U, diagonalize h, diagonal_apply_eq, Complex.ofReal_re]
    have h₂ : m (D - T) i - m (D - S) i = m (S - T) i := by
      simp only [m, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re]
      ring
    rw [← h₁, ← h₂]
    simpa only [abs_of_nonneg h₀] using abs_sub (m (D - T) i) (m (D - S) i)
  have hmeas : ∑ i, |m (D - T) i| ≤ traceNorm (hD.sub hT.isHermitian) :=
    ReflectionCost.sum_abs_diag_le _ U
  have hmass : ∑ i, m (D - S) i = 1 - S.trace.re := by
    rw [show (∑ i, m (D - S) i) = _ from trace_rotated U (D - S)]
    simp [hd]
  have hsum : traceNorm h ≤ ∑ i, (|m (D - T) i| + m (D - S) i) :=
    sum_le_sum fun i _ ↦ he i
  rw [sum_add_distrib, hmass] at hsum
  have hb := (le_max_right _ _).trans (rank_bound hS hT hr)
  rw [ht, Complex.one_re] at hb
  linarith

variable {A B C I : Type*}

/-- Exchange the first two outputs, preserving the common survivor register. -/
def other (V : Matrix (A × B × C) I ℂ) : Matrix (B × A × C) I ℂ :=
  V.submatrix (fun b ↦ (b.2.1, b.1, b.2.2)) id

@[simp] theorem other_other (V : Matrix (A × B × C) I ℂ) : other (other V) = V := rfl

variable [Fintype A] [Fintype B] [Fintype C] [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem other_isometry {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1) :
    (other V)ᴴ * other V = 1 := by
  let e : (B × A × C) ≃ (A × B × C) :=
    ⟨fun b ↦ (b.2.1, b.1, b.2.2), fun a ↦ (a.2.1, a.1, a.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  change (V.submatrix e id)ᴴ * V.submatrix e id = _
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ id e id e.bijective, hV]
  rfl

/-- Unhalved trace error on the erased output and the whole maximally entangled reference. -/
def err [Nonempty I] {X S : Type*} [Fintype X] [Fintype S] [DecidableEq X]
    (W : Matrix (X × S) I ℂ) {σ : Matrix X X ℂ} (hσ : σ.PosSemidef) : ℝ :=
  traceNorm ((erasedRef_posSemidef W).isHermitian.sub (decoupled_posSemidef hσ).isHermitian)

variable [DecidableEq A] [DecidableEq B] [Nonempty I]

omit [Fintype C] [DecidableEq B] [DecidableEq A] in
open scoped Classical in
private lemma normalized {V : Matrix (A × B) I ℂ} (hV : Vᴴ * V = 1) :
    (erasedRef V).trace = 1 :=
  (uniform_target V hV (Function.Embedding.refl A) univ (by simp) (p := 0) le_rfl).1

private def rotate (V : Matrix (A × B × C) I ℂ) (U : unitaryGroup B ℂ) :
    Matrix (A × B × C) I ℂ :=
  of fun x i ↦ ∑ b, star (U b x.2.1) * V (x.1, b, x.2.2) i

omit [Fintype A] [DecidableEq A] [DecidableEq I] [Nonempty I] in
private lemma rotate_left (V : Matrix (A × B × C) I ℂ) (U : unitaryGroup B ℂ) :
    erasedRef (rotate V U) = erasedRef V := by
  classical
  let W : unitaryGroup (B × C) ℂ :=
    ⟨(U : Matrix B B ℂ).map star ⊗ₖ (1 : Matrix C C ℂ),
      kronecker_mem_unitary (map_star_mem_unitaryGroup_iff.mpr U.property)
        (show (1 : Matrix C C ℂ) ∈ unitary (Matrix C C ℂ) from one_mem _)⟩
  have h : reshape (rotate V U) = reshape V * (W : Matrix (B × C) (B × C) ℂ) := by
    ext ⟨a, i⟩ ⟨b, c⟩
    simp [W, reshape, rotate, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      mul_comm]
  have hw : (W : Matrix (B × C) (B × C) ℂ) * (W : Matrix (B × C) (B × C) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self W
  rw [erasedRef, h, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (W : Matrix (B × C) (B × C) ℂ), hw, Matrix.one_mul]
  rfl

private def onFirst (U : unitaryGroup B ℂ) : unitaryGroup (B × I) ℂ :=
  ⟨(U : Matrix B B ℂ) ⊗ₖ (1 : Matrix I I ℂ),
    kronecker_mem_unitary U.property (show (1 : Matrix I I ℂ) ∈ unitary (Matrix I I ℂ)
      from one_mem _)⟩

omit [DecidableEq A] [Nonempty I] in
private lemma rotate_right (V : Matrix (A × B × C) I ℂ) (U : unitaryGroup B ℂ) :
    erasedRef (other (rotate V U)) =
      (onFirst (I := I) U : Matrix (B × I) (B × I) ℂ)ᴴ * erasedRef (other V) *
        (onFirst (I := I) U : Matrix (B × I) (B × I) ℂ) := by
  have h : reshape (other (rotate V U)) =
      (onFirst (I := I) U : Matrix (B × I) (B × I) ℂ)ᴴ * reshape (other V) := by
    ext ⟨b, i⟩ ⟨a, c⟩
    simp [onFirst, reshape, other, rotate, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  simp only [erasedRef, h, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

private def slice (V : Matrix (A × B × C) I ℂ) (J : Finset B) :
    Matrix (A × J × C) I ℂ :=
  of fun x i ↦ V (x.1, x.2.1, x.2.2) i

omit [Fintype A] [DecidableEq A] [DecidableEq I] [Nonempty I] in
private lemma split (V : Matrix (A × B × C) I ℂ) (J : Finset B) :
    erasedRef V - erasedRef (slice V J) = erasedRef (slice V Jᶜ) := by
  rw [sub_eq_iff_eq_add]
  ext x y
  simp only [erasedRef, Matrix.smul_apply, Matrix.add_apply, ← smul_add, Matrix.mul_apply,
    reshape, of_apply, conjTranspose_apply, Fintype.sum_prod_type, slice]
  let f (b : B) := ∑ c, V (x.1, b, c) x.2 * star (V (y.1, b, c) y.2)
  rw [← sum_subtype J (fun b ↦ Iff.rfl) f, ← sum_subtype Jᶜ (fun b ↦ Iff.rfl) f,
    add_comm, sum_add_sum_compl]

omit [Fintype B] [DecidableEq B] [DecidableEq A] [DecidableEq I] [Nonempty I] in
private lemma slice_mass (V : Matrix (A × B × C) I ℂ) (J : Finset B) :
    (erasedRef (slice V J)).trace.re =
      ∑ x ∈ J ×ˢ (univ : Finset I), (erasedRef (other V) x x).re := by
  rw [← Complex.re_sum, sum_product,
    sum_subtype J (F := inferInstanceAs (Fintype J)) (fun b ↦ Iff.rfl)]
  simp only [erasedRef, trace, diag_apply, Matrix.smul_apply, Matrix.mul_apply, reshape,
    of_apply, conjTranspose_apply, Fintype.sum_prod_type, slice, other, submatrix_apply,
    id_eq, smul_eq_mul, mul_sum]
  rw [sum_comm (s := univ (α := A)) (t := univ (α := I)),
    sum_comm (s := univ (α := J)) (t := univ (α := I))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

omit [DecidableEq A] [Fintype C] in
private lemma product_mass (τ : Matrix B B ℂ) (U : unitaryGroup B ℂ) (J : Finset B) :
    (∑ x ∈ J ×ˢ (univ : Finset I),
      (((onFirst (I := I) U : Matrix (B × I) (B × I) ℂ)ᴴ * decoupled (I := I) τ *
        (onFirst (I := I) U : Matrix (B × I) (B × I) ℂ)) x x).re) =
        ∑ j ∈ J, (((U : Matrix B B ℂ)ᴴ * τ * U) j j).re := by
  simp only [onFirst, decoupled, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, sum_product, kronecker_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← Complex.re_sum, sum_const, card_univ, nsmul_eq_mul, mul_left_comm,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one]

/-- A measurement on the second erased register of a common encoder.
The selected mass on that register draws on at most `J.card * Fintype.card C`
survivor labels in the first cut. -/
theorem measurement {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) (U : unitaryGroup B ℂ) (J : Finset B) :
    2 * ((∑ j ∈ J, (((U : Matrix B B ℂ)ᴴ * τ * U) j j).re) +
      spectralTail (decoupled_posSemidef (I := I) hσ).isHermitian
        (J.card * Fintype.card C) - 1) ≤ err V hσ + err (other V) hτ := by
  let W := slice (rotate V U) J
  have hp : (erasedRef V - erasedRef W).PosSemidef := by
    have he := split (rotate V U) J
    rw [rotate_left] at he
    rw [show erasedRef V - erasedRef W = _ from he]
    exact erasedRef_posSemidef _
  have hr : (erasedRef W).rank ≤ J.card * Fintype.card C := by
    unfold erasedRef
    rw [← Matrix.smul_mul]
    apply (rank_mul_le_left _ _).trans
    simpa only [Fintype.card_prod, Fintype.card_coe] using
      rank_le_card_width ((Fintype.card I : ℂ)⁻¹ • reshape W)
  have ha := substate_bound (erasedRef_posSemidef W).isHermitian
    (erasedRef_posSemidef V).isHermitian (decoupled_posSemidef hσ)
    hp (normalized hV) (by rw [trace_decoupled, hs]) hr
  have hb := measured_mass (erasedRef_posSemidef (other V)).isHermitian
    (decoupled_posSemidef hτ).isHermitian
    (by rw [normalized (other_isometry hV), trace_decoupled, ht])
    (onFirst (I := I) U) (J ×ˢ univ)
  rw [product_mass, ← rotate_right, ← slice_mass] at hb
  unfold err
  linarith only [ha, hb]


/-- The ordered head and tail partition the real trace. -/
theorem head_add_tail {D : Matrix N N ℂ} (hD : D.IsHermitian) (s : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin (Fintype.card N) ↦ i.val < s), hD.eigenvalues₀ i) +
      spectralTail hD s = D.trace.re := by
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h : D.trace.re = ∑ i, hD.eigenvalues i := by
    rw [hD.trace_eq_sum_eigenvalues]
    simp
  rw [spectralTail, h]
  simp_rw [← not_lt (a := _) (b := s)]
  rw [sum_filter_add_sum_filter_not]
  exact Fintype.sum_equiv e _ _ fun j ↦ by simp [Matrix.IsHermitian.eigenvalues, e]

/-- Compare the entire ordered spectrum on the second cut with the product spectrum
on the first. The same inequality holds with the two registers interchanged. -/
theorem spectral {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) {t : ℕ} (htB : t ≤ Fintype.card B) :
    2 * (spectralTail (decoupled_posSemidef (I := I) hσ).isHermitian
      (t * Fintype.card C) - spectralTail hτ.isHermitian t) ≤ err V hσ + err (other V) hτ := by
  let e : Fin (Fintype.card B) ≃ B := Fintype.equivOfCardEq (Fintype.card_fin _)
  let J := univ.filter fun i : Fin (Fintype.card B) ↦ i.val < t
  have hm := measurement hV hσ hτ hs ht hτ.isHermitian.eigenvectorUnitary (J.map e.toEmbedding)
  have hJ : J.card = t := by simp [J, Fin.card_filter_val_lt, htB]
  rw [card_map, hJ, diagonalize hτ.isHermitian, sum_map] at hm
  have hd : ∀ i, hτ.isHermitian.eigenvalues (e i) = hτ.isHermitian.eigenvalues₀ i :=
    fun i ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
  simp only [diagonal_apply_eq, Complex.ofReal_re, Equiv.toEmbedding_apply, hd] at hm
  have he := head_add_tail hτ.isHermitian t
  rw [ht, Complex.one_re] at he
  linarith only [he, hm]

open scoped Matrix.Norms.L2Operator

private lemma norm_spectrum {D : Matrix N N ℂ} (hD : D.IsHermitian) :
    ‖D‖ = ‖fun i ↦ (hD.eigenvalues i : ℂ)‖ := by
  conv_lhs => rw [hD.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  rfl

/-- Every eigenvalue of a positive matrix is bounded by its operator norm. -/
theorem eigenvalue_le {D : Matrix N N ℂ} (hD : D.PosSemidef) (i : N) :
    hD.isHermitian.eigenvalues i ≤ ‖D‖ := by
  rw [norm_spectrum hD.isHermitian]
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD.eigenvalues_nonneg i)] using
    norm_le_pi_norm (fun j ↦ (hD.isHermitian.eigenvalues j : ℂ)) i

private lemma norm_attained {D : Matrix N N ℂ} (hD : D.PosSemidef) (ht : D.trace = 1) :
    ∃ i, hD.isHermitian.eigenvalues i = ‖D‖ := by
  have hn : Nonempty N := by
    by_contra! h
    simp [trace] at ht
  obtain ⟨i, _, hi⟩ := exists_max_image univ hD.isHermitian.eigenvalues univ_nonempty
  refine ⟨i, le_antisymm (eigenvalue_le hD i) ?_⟩
  rw [norm_spectrum hD.isHermitian, pi_norm_le_iff_of_nonneg (hD.eigenvalues_nonneg i)]
  intro j
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD.eigenvalues_nonneg j)] using
    hi j (mem_univ _)

private lemma head_le {D : Matrix N N ℂ} (hD : D.PosSemidef) (s : ℕ) :
    D.trace.re - spectralTail hD.isHermitian s ≤ s * ‖D‖ := by
  rw [← head_add_tail hD.isHermitian s, add_sub_cancel_right]
  calc
    _ ≤ ∑ _i ∈ univ.filter (fun i : Fin (Fintype.card N) ↦ i.val < s), ‖D‖ := by
      apply sum_le_sum
      intro i _
      let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin _)
      simpa [Matrix.IsHermitian.eigenvalues, e] using eigenvalue_le hD (e i)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) (norm_nonneg _)

omit [Nonempty I] in
private lemma rotate_product {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    let W := (onFirst (I := I) hσ.isHermitian.eigenvectorUnitary :
      Matrix (A × I) (A × I) ℂ)
    Wᴴ * decoupled σ * W = diagonal (fun x : A × I ↦
      (hσ.isHermitian.eigenvalues x.1 : ℂ) * (Fintype.card I : ℂ)⁻¹) := by
  simp only [onFirst, decoupled, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, diagonalize hσ.isHermitian]
  rw [Matrix.mul_one, ← diagonal_one, ← diagonal_smul, diagonal_kronecker_diagonal]
  congr 1
  funext x
  simp

omit [Nonempty I] in
/-- Product with the maximally mixed reference repeats every scaled eigenvalue. -/
theorem charpoly_product {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    (decoupled (I := I) σ).charpoly = (diagonal (fun x : A × I ↦
      (hσ.isHermitian.eigenvalues x.1 : ℂ) * (Fintype.card I : ℂ)⁻¹)).charpoly := by
  let W := onFirst (I := I) hσ.isHermitian.eigenvectorUnitary
  rw [← rotate_product hσ]
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] using
    (charpoly_unitary_conjugate (star W) (decoupled (I := I) σ)).symm

private lemma product_norm {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    ‖decoupled (I := I) σ‖ ≤ ‖σ‖ / (Fintype.card I : ℝ) := by
  let W := onFirst (I := I) hσ.isHermitian.eigenvectorUnitary
  have he : ‖decoupled (I := I) σ‖ =
      ‖(W : Matrix (A × I) (A × I) ℂ)ᴴ * decoupled (I := I) σ *
        (W : Matrix (A × I) (A × I) ℂ)‖ := by
    rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  rw [he, rotate_product hσ, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hσ.eigenvalues_nonneg _), norm_inv, Complex.norm_natCast, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (eigenvalue_le hσ _) (by positivity)

/-- A single top eigenvector of the second target consumes at most the common
survivor dimension times the operator norm of the first product target, up to error. -/
theorem one_direction {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) :
    2 * (‖τ‖ - (Fintype.card C : ℝ) / Fintype.card I * ‖σ‖) ≤
      err V hσ + err (other V) hτ := by
  obtain ⟨i, hi⟩ := norm_attained hτ ht
  have hm := measurement hV hσ hτ hs ht hτ.isHermitian.eigenvectorUnitary {i}
  rw [card_singleton, one_mul, sum_singleton, diagonalize hτ.isHermitian, diagonal_apply_eq,
    Complex.ofReal_re, hi] at hm
  have he := (head_le (decoupled_posSemidef (I := I) hσ) (Fintype.card C)).trans
    (mul_le_mul_of_nonneg_left (product_norm hσ) (by positivity))
  rw [trace_decoupled, hs, Complex.one_re, ← mul_div_assoc, mul_comm _ ‖σ‖,
    mul_div_assoc, mul_comm ‖σ‖] at he
  linarith only [hm, he]

/-- A dimension obstruction for arbitrary choices of the two normalized targets,
with the larger operator norm controlling the joint error. -/
theorem operator_bound {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) :
    2 * (1 - (Fintype.card C : ℝ) / Fintype.card I) * max ‖σ‖ ‖τ‖ ≤
      err V hσ + err (other V) hτ := by
  have hn : 0 ≤ (Fintype.card C : ℝ) / Fintype.card I := by positivity
  rcases le_total ‖σ‖ ‖τ‖ with h | h
  · rw [max_eq_right h]
    linarith only [one_direction hV hσ hτ hs ht, mul_le_mul_of_nonneg_left h hn]
  · rw [max_eq_left h, add_comm]
    have hm := one_direction (other_isometry hV) hτ hσ ht hs
    rw [other_other] at hm
    linarith only [hm, mul_le_mul_of_nonneg_left h hn]

/-- When the logical dimension exceeds the common survivor dimension,
even optimizing both target states leaves a positive joint error. -/
theorem dimension_bound {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) (hc : Fintype.card C < Fintype.card I) :
    2 * (1 - (Fintype.card C : ℝ) / Fintype.card I) / Fintype.card B ≤
      err V hσ + err (other V) hτ := by
  obtain ⟨b, _⟩ := norm_attained hτ ht
  have hB : Nonempty B := ⟨b⟩
  have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hk : 0 ≤ 1 - (Fintype.card C : ℝ) / Fintype.card I :=
    sub_nonneg.mpr ((div_le_one hi).mpr (by exact_mod_cast hc.le))
  have h₁ : 1 / (Fintype.card B : ℝ) ≤ ‖τ‖ := by
    rw [div_le_iff₀ hb, mul_comm]
    calc
      1 = ∑ i, hτ.isHermitian.eigenvalues i := by
        have he := hτ.isHermitian.trace_eq_sum_eigenvalues
        rw [ht] at he
        simpa using congrArg Complex.re he
      _ ≤ ∑ _i : B, ‖τ‖ := sum_le_sum fun i _ ↦ eigenvalue_le hτ i
      _ = _ := by simp
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (le_max_right _ _))
    (mul_nonneg (by norm_num) hk)).trans (operator_bound hV hσ hτ hs ht)

end TDCSG.Physics.SurplusMemory.JointTail

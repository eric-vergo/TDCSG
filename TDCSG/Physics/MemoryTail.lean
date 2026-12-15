/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.MemoryBudgetRank
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Erased-reference rank and spectral tails
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder

namespace TDCSG.Physics.SurplusMemory.MemoryTail

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The trace norm of a Hermitian matrix, computed from its real eigenvalues. -/
def traceNorm {D : Matrix N N ℂ} (hD : D.IsHermitian) : ℝ :=
  ∑ i, |hD.eigenvalues i|

/-- Sum the eigenvalues after the first `s`, counted with multiplicity
and ordered from largest to smallest. -/
def spectralTail {T : Matrix N N ℂ} (hT : T.IsHermitian) (s : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin (Fintype.card N) ↦ s ≤ i.val), hT.eigenvalues₀ i

private lemma weighted_sum_le_head {n : ℕ} (a w : Fin n → ℝ) (ha : Antitone a)
    (ha₀ : ∀ i, 0 ≤ a i) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    {s : ℕ} (hw : ∑ i, w i ≤ s) :
    ∑ i, w i * a i ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < s), a i := by
  by_cases hs : s < n
  · let c := a ⟨s, hs⟩
    have hc : 0 ≤ c := ha₀ _
    have hsum : ∑ i, w i * (a i - c) ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < s),
        (a i - c) := by
      rw [sum_filter]
      apply sum_le_sum
      intro i _
      split_ifs with hi
      · exact mul_le_of_le_one_left (sub_nonneg.mpr (ha hi.le)) (hw₁ i)
      · exact mul_nonpos_of_nonneg_of_nonpos (hw₀ i)
          (sub_nonpos.mpr (ha (Nat.le_of_not_gt hi)))
    rw [sum_sub_distrib] at hsum
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul] at hsum
    rw [sum_const, nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hs.le] at hsum
    linarith [mul_le_mul_of_nonneg_right hw hc]
  · have hf : univ.filter (fun i : Fin n ↦ i.val < s) = univ :=
      filter_true_of_mem fun i _ ↦ i.isLt.trans_le (Nat.le_of_not_gt hs)
    rw [hf]
    exact sum_le_sum fun i _ ↦ mul_le_of_le_one_left (ha₀ i) (hw₁ i)

private def overlap (U : unitaryGroup N ℂ) (i j : N) : ℝ :=
  Complex.normSq (U i j)

private lemma overlap_nonneg (U : unitaryGroup N ℂ) (i j : N) : 0 ≤ overlap U i j :=
  Complex.normSq_nonneg _

private lemma sum_overlap_row (U : unitaryGroup N ℂ) (i : N) :
    ∑ j, overlap U i j = 1 := by
  have h := congrArg (fun M : Matrix N N ℂ ↦ (M i i).re) (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.re_sum, overlap,
    Complex.mul_conj] using h

private lemma sum_overlap_col (U : unitaryGroup N ℂ) (j : N) :
    ∑ i, overlap U i j = 1 := by
  have h := congrArg (fun M : Matrix N N ℂ ↦ (M j j).re) (Unitary.coe_star_mul_self U)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.re_sum, overlap,
    Complex.normSq_apply] using h

private def observed (U : unitaryGroup N ℂ) (J : Finset N) (M : Matrix N N ℂ) : ℝ :=
  ∑ i ∈ J, ((star U * M * U : Matrix N N ℂ) i i).re

private lemma observed_sub (U : unitaryGroup N ℂ) (J : Finset N) (D T : Matrix N N ℂ) :
    observed U J (D - T) = observed U J D - observed U J T := by
  simp [observed, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]

private lemma observed_univ (U : unitaryGroup N ℂ) (M : Matrix N N ℂ) :
    observed U univ M = M.trace.re := by
  rw [observed, ← Complex.re_sum]
  change (star U * M * U : Matrix N N ℂ).trace.re = M.trace.re
  rw [trace_mul_cycle, Unitary.coe_mul_star_self, one_mul]

private lemma observed_eq_weighted (U : unitaryGroup N ℂ) (J : Finset N)
    {M : Matrix N N ℂ} (hM : M.IsHermitian) :
    observed U J M =
      ∑ j, (∑ i ∈ J, overlap (star U * hM.eigenvectorUnitary) i j) * hM.eigenvalues j := by
  let W := star U * hM.eigenvectorUnitary
  have hM' : (star U * M * U : Matrix N N ℂ) =
      W * diagonal (fun j ↦ (hM.eigenvalues j : ℂ)) * star W := by
    conv_lhs => arg 1; arg 2; rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change (star U : Matrix N N ℂ) *
        (hM.eigenvectorUnitary * diagonal (fun j ↦ (hM.eigenvalues j : ℂ)) *
          (star hM.eigenvectorUnitary : Matrix N N ℂ)) * U =
      ((star U : Matrix N N ℂ) * hM.eigenvectorUnitary) *
        diagonal (fun j ↦ (hM.eigenvalues j : ℂ)) *
          star ((star U : Matrix N N ℂ) * hM.eigenvectorUnitary)
    simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [observed, hM']
  simp only [Matrix.mul_apply (M := (W : Matrix N N ℂ) * diagonal _), Matrix.mul_diagonal,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_right_comm]
  change (((W : Matrix N N ℂ) i j * conj ((W : Matrix N N ℂ) i j)) *
    (hM.eigenvalues j : ℂ)).re = overlap W i j * hM.eigenvalues j
  rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

private lemma overlap_weight_bounds (U : unitaryGroup N ℂ) (J : Finset N) (j : N) :
    0 ≤ ∑ i ∈ J, overlap U i j ∧ ∑ i ∈ J, overlap U i j ≤ 1 := by
  refine ⟨sum_nonneg fun i _ ↦ overlap_nonneg _ _ _, ?_⟩
  rw [← sum_overlap_col U j]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ overlap_nonneg _ _ _

private lemma sum_overlap_weights (U : unitaryGroup N ℂ) (J : Finset N) :
    ∑ j, ∑ i ∈ J, overlap U i j = J.card := by
  rw [sum_comm]
  simp [sum_overlap_row]

private lemma trace_re_eq_sum_eigenvalues {M : Matrix N N ℂ} (hM : M.IsHermitian) :
    M.trace.re = ∑ i, hM.eigenvalues i := by
  rw [hM.trace_eq_sum_eigenvalues]
  simp


private lemma observed_le_head {T : Matrix N N ℂ} (hT : T.PosSemidef)
    (U : unitaryGroup N ℂ) (J : Finset N) {s : ℕ} (hJ : J.card ≤ s) :
    observed U J T + spectralTail hT.isHermitian s ≤ T.trace.re := by
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin _)
  let W := star U * hT.isHermitian.eigenvectorUnitary
  let w : Fin (Fintype.card N) → ℝ := fun j ↦ ∑ i ∈ J, overlap W i (e j)
  have hw : ∑ j, w j ≤ s := by
    rw [Fintype.sum_equiv e w (fun j ↦ ∑ i ∈ J, overlap W i j) (fun _ ↦ rfl),
      sum_overlap_weights]
    exact_mod_cast hJ
  have ha (j) : 0 ≤ hT.isHermitian.eigenvalues₀ j := by
    simpa [Matrix.IsHermitian.eigenvalues, e] using hT.eigenvalues_nonneg (e j)
  have hh := weighted_sum_le_head _ w hT.isHermitian.eigenvalues₀_antitone ha
    (fun j ↦ (overlap_weight_bounds W J (e j)).1)
    (fun j ↦ (overlap_weight_bounds W J (e j)).2) hw
  calc
    _ = (∑ j, w j * hT.isHermitian.eigenvalues₀ j) +
        spectralTail hT.isHermitian s := by
      rw [observed_eq_weighted U J hT.isHermitian]
      congr 1
      exact (Fintype.sum_equiv e _ _ fun j ↦
        by simp [w, W, Matrix.IsHermitian.eigenvalues, e]).symm
    _ ≤ (∑ j ∈ univ.filter (fun j : Fin (Fintype.card N) ↦ j.val < s),
        hT.isHermitian.eigenvalues₀ j) + spectralTail hT.isHermitian s :=
      add_le_add hh le_rfl
    _ = T.trace.re := by
      rw [spectralTail, trace_re_eq_sum_eigenvalues hT.isHermitian]
      have hf : univ.filter (fun j : Fin (Fintype.card N) ↦ s ≤ j.val) =
          univ.filter (fun j : Fin (Fintype.card N) ↦ ¬j.val < s) := by
        ext j
        simp [not_lt]
      rw [hf]
      rw [sum_filter_add_sum_filter_not]
      exact Fintype.sum_equiv e _ _ fun j ↦ by simp [Matrix.IsHermitian.eigenvalues, e]

private lemma observed_ge_neg {D : Matrix N N ℂ} (hD : D.IsHermitian)
    (U : unitaryGroup N ℂ) (J : Finset N) :
    -(∑ i, max (-hD.eigenvalues i) 0) ≤ observed U J D := by
  rw [observed_eq_weighted U J hD, ← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  rcases overlap_weight_bounds (star U * hD.eigenvectorUnitary) J i with ⟨h₀, h₁⟩
  by_cases hi : hD.eigenvalues i ≤ 0
  · rw [max_eq_left (neg_nonneg.mpr hi), neg_neg]
    exact le_mul_of_le_one_left hi h₁
  · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hi)), neg_zero]
    exact mul_nonneg h₀ (le_of_not_ge hi)

private lemma traceNorm_eq_trace_add_negative {D : Matrix N N ℂ} (hD : D.IsHermitian) :
    traceNorm hD = D.trace.re + 2 * ∑ i, max (-hD.eigenvalues i) 0 := by
  rw [traceNorm, trace_re_eq_sum_eigenvalues hD, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : 0 ≤ hD.eigenvalues i
  · simp [abs_of_nonneg hi, max_eq_right (neg_nonpos.mpr hi)]
  · rw [abs_of_neg (lt_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]
    ring

/-- The target tail beyond the rank bound must appear in the negative
part of the difference. The bound also accounts for unequal traces. -/
theorem rank_bound {D T : Matrix N N ℂ} (hD : D.IsHermitian) (hT : T.PosSemidef)
    {s : ℕ} (hr : D.rank ≤ s) :
    max |D.trace.re - T.trace.re| (2 * spectralTail hT.isHermitian s + D.trace.re - T.trace.re) ≤
      traceNorm (hD.sub hT.isHermitian) := by
  let U := hD.eigenvectorUnitary
  let J := univ.filter fun i ↦ hD.eigenvalues i ≠ 0
  let K := univ.filter fun i ↦ ¬hD.eigenvalues i ≠ 0
  have hJ : J.card ≤ s := by
    simpa only [J, ← Fintype.card_subtype, ← hD.rank_eq_card_non_zero_eigs] using hr
  have hKT : spectralTail hT.isHermitian s ≤ observed U K T := by
    have hsum : observed U J T + observed U K T = T.trace.re := by
      rw [← observed_univ U T]
      exact sum_filter_add_sum_filter_not _ _ _
    linarith [observed_le_head hT U J hJ]
  have hKD : observed U K D = 0 := by
    unfold observed
    rw [show (star U * D * U : Matrix N N ℂ) =
        diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) by
      simpa only [U, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, Function.comp_def] using!
        hD.conjStarAlgAut_star_eigenvectorUnitary]
    exact sum_eq_zero fun i hi ↦ by simp [not_not.mp (mem_filter.mp hi).2]
  have hneg := observed_ge_neg (hD.sub hT.isHermitian) U K
  rw [observed_sub, hKD, zero_sub] at hneg
  have ht : (D - T).trace.re = D.trace.re - T.trace.re := by simp
  refine max_le ?_ ?_
  · rw [← ht, trace_re_eq_sum_eigenvalues (hD.sub hT.isHermitian), traceNorm]
    exact abs_sum_le_sum_abs _ _
  · rw [traceNorm_eq_trace_add_negative, ht]
    linarith

/-- One target-tail mass is a lower bound even when the tested block is
subnormalized or the traces differ. -/
theorem spectralTail_le_traceNorm {D T : Matrix N N ℂ} (hD : D.IsHermitian) (hT : T.PosSemidef)
    {s : ℕ} (hr : D.rank ≤ s) :
    spectralTail hT.isHermitian s ≤ traceNorm (hD.sub hT.isHermitian) := by
  have h := rank_bound hD hT hr
  linarith [(le_max_left _ _).trans h, (le_max_right _ _).trans h,
    neg_le_abs (D.trace.re - T.trace.re)]

/-- Equal traces, including equal subnormalized traces, give the full factor two. -/
theorem two_mul_spectralTail_le_traceNorm {D T : Matrix N N ℂ} (hD : D.IsHermitian)
    (hT : T.PosSemidef) {s : ℕ} (hr : D.rank ≤ s) (ht : D.trace = T.trace) :
    2 * spectralTail hT.isHermitian s ≤ traceNorm (hD.sub hT.isHermitian) := by
  simpa [ht] using (le_max_right _ _).trans (rank_bound hD hT hr)


open Polynomial in
private lemma roots_charpoly_diagonal_real {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℝ) :
    (diagonal (fun i ↦ (a i : ℂ))).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ a) (univ : Finset J).val := by
  rw [charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Function.comp_apply]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _

/-- A Hermitian matrix with the characteristic polynomial of a real diagonal
matrix has trace norm equal to the sum of the absolute diagonal entries. -/
theorem traceNorm_of_charpoly_diagonal {D : Matrix N N ℂ} (hD : D.IsHermitian) (a : N → ℝ)
    (h : D.charpoly = (diagonal (fun i ↦ (a i : ℂ))).charpoly) :
    traceNorm hD = ∑ i, |a i| := by
  have he := hD.roots_charpoly_eq_eigenvalues
  rw [h, roots_charpoly_diagonal_real] at he
  have hm : Multiset.map hD.eigenvalues (univ : Finset N).val =
      Multiset.map a (univ : Finset N).val := by
    apply Multiset.map_injective Complex.ofReal_injective
    simp only [Multiset.map_map]
    exact he.symm
  simpa only [traceNorm, sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun l : Multiset ℝ ↦ (l.map abs).sum) hm

/-- A real diagonal list in decreasing order gives the ordered eigenvalues
of any Hermitian matrix with the same characteristic polynomial. -/
theorem eigenvalues₀_of_charpoly_diagonal {D : Matrix N N ℂ} (hD : D.IsHermitian)
    (a : Fin (Fintype.card N) → ℝ) (ha : Antitone a)
    (h : D.charpoly = (diagonal (fun i ↦ (a i : ℂ))).charpoly) :
    hD.eigenvalues₀ = a := by
  rw [← List.ofFn_inj, ← hD.sort_roots_charpoly_eq_eigenvalues₀, h,
    roots_charpoly_diagonal_real]
  simp only [Function.comp_def, Fin.univ_val_map,
    Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact ha.sortedGE_ofFn

/-- Unitary conjugation leaves the characteristic polynomial unchanged. -/
theorem charpoly_unitary_conjugate (U : unitaryGroup N ℂ) (D : Matrix N N ℂ) :
    ((U : Matrix N N ℂ) * D * (star U : Matrix N N ℂ)).charpoly = D.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]


omit [Fintype N] [DecidableEq N] in
private lemma exists_prescribed_mass (a : N → ℝ) (ha : ∀ i, 0 ≤ a i) (J : Finset N)
    (hJ : J.Nonempty) {m : ℝ} (hm : 0 ≤ m) :
    ∃ d : N → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i ∉ J, d i = 0) ∧
      (∑ i ∈ J, d i) = m ∧
      (∑ i ∈ J, |d i - a i|) = |m - ∑ i ∈ J, a i| := by
  classical
  let b := ∑ i ∈ J, a i
  have hb₀ : 0 ≤ b := sum_nonneg fun i _ ↦ ha i
  rcases le_or_gt m b with hl | hl
  · let d : N → ℝ := fun i ↦ if i ∈ J then m / b * a i else 0
    have hd : ∑ i ∈ J, d i = m := by
      simp only [d, sum_ite_mem, inter_self, ← mul_sum]
      change m / b * b = m
      by_cases hb : b = 0
      · have : m = 0 := by linarith
        simp [this]
      · exact div_mul_cancel₀ m hb
    refine ⟨d, fun i ↦ ?_, fun i hi ↦ ite_eq_right hi, hd, ?_⟩
    · dsimp [d]
      split_ifs
      · exact mul_nonneg (div_nonneg hm hb₀) (ha i)
      · exact le_rfl
    · have hle (i) (hi : i ∈ J) : d i ≤ a i := by
        simp only [d, ite_eq_left hi]
        apply mul_le_of_le_one_left (ha i)
        by_cases hb : 0 < b
        · exact (div_le_one hb).mpr hl
        · have : m = 0 := by linarith
          simp [this]
      rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub, ← hd, ← sum_sub_distrib]
      exact sum_congr rfl fun i hi ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hle i hi)), neg_sub]
  · obtain ⟨j, hj⟩ := hJ
    let d : N → ℝ := fun i ↦ if i ∈ J then a i + (if i = j then m - b else 0) else 0
    have hd : ∑ i ∈ J, d i = m := by
      simp only [d, sum_ite_mem, inter_self, sum_add_distrib, sum_ite_eq', ite_eq_left hj]
      change b + (m - b) = m
      ring
    refine ⟨d, fun i ↦ ?_, fun i hi ↦ ite_eq_right hi, hd, ?_⟩
    · dsimp [d]
      split_ifs <;> linarith [ha i]
    · have hle (i) (hi : i ∈ J) : a i ≤ d i := by
        simp only [d, ite_eq_left hi]
        split_ifs <;> linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hl.le), ← hd, ← sum_sub_distrib]
      exact sum_congr rfl fun i hi ↦ abs_of_nonneg (sub_nonneg.mpr (hle i hi))

/-- For positive rank budget on a nonempty index type, the sharp lower bound
is attained by a positive semidefinite matrix of any prescribed nonnegative mass. -/
theorem exists_rank_bound_eq [Nonempty N] {T : Matrix N N ℂ} (hT : T.PosSemidef)
    {s : ℕ} (hs : 0 < s) {m : ℝ} (hm : 0 ≤ m) :
    ∃ (D : Matrix N N ℂ) (hD : D.PosSemidef), D.rank ≤ s ∧ D.trace.re = m ∧
      traceNorm (hD.isHermitian.sub hT.isHermitian) =
        max |m - T.trace.re| (2 * spectralTail hT.isHermitian s + m - T.trace.re) := by
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin _)
  let J : Finset N := (univ.filter (fun i : Fin (Fintype.card N) ↦ i.val < s)).map e.toEmbedding
  let a := hT.isHermitian.eigenvalues
  let b := ∑ i ∈ J, a i
  have hJ : J.Nonempty := ⟨e ⟨0, Fintype.card_pos⟩, mem_map.mpr
    ⟨_, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩⟩
  have hJc : ∑ i ∈ Jᶜ, a i = spectralTail hT.isHermitian s := by
    exact (Finset.sum_equiv e (fun i ↦ by simp [J, not_lt])
      (fun i _ ↦ by simp [a, Matrix.IsHermitian.eigenvalues, e])).symm
  have ht : T.trace.re = b + spectralTail hT.isHermitian s := by
    rw [← hJc, trace_re_eq_sum_eigenvalues hT.isHermitian]
    exact (sum_add_sum_compl J a).symm
  obtain ⟨d, hd₀, hd, hdm, hda⟩ := exists_prescribed_mass a hT.eigenvalues_nonneg J hJ hm
  let U := hT.isHermitian.eigenvectorUnitary
  let C : Matrix N N ℂ := diagonal fun i ↦ (d i : ℂ)
  let D : Matrix N N ℂ := U * C * (star U : Matrix N N ℂ)
  have hD : D.PosSemidef := by
    apply (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff (U := (U : Matrix N N ℂ))).mpr
    exact posSemidef_diagonal_iff.mpr fun i ↦ by simpa using hd₀ i
  have hr : D.rank ≤ s := by
    calc
      _ ≤ C.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      _ ≤ J.card := by
        change (diagonal (fun i ↦ (d i : ℂ))).rank ≤ J.card
        rw [Matrix.rank_diagonal, Fintype.card_subtype]
        exact card_le_card fun i hi ↦ by
          by_contra hi'
          exact (mem_filter.mp hi).2 (by simp [hd i hi'])
      _ ≤ s := by simp [J, Fin.card_filter_val_lt]
  have hDt : D.trace.re = m := by
    change (((U : Matrix N N ℂ) * C * (star U : Matrix N N ℂ)).trace).re = m
    rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    change (diagonal (fun i ↦ (d i : ℂ))).trace.re = m
    rw [trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [← sum_add_sum_compl J d, hdm, sum_eq_zero (fun i hi ↦ hd i (mem_compl.mp hi)), add_zero]
  have hsub : D - T = U * diagonal (fun i ↦ ((d i - a i : ℝ) : ℂ)) * (star U : Matrix N N ℂ) := by
    conv_lhs => arg 2; rw [hT.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [D, C, a, U, Complex.ofReal_sub, ← diagonal_sub, ← Matrix.mul_sub, ← Matrix.sub_mul]
    rfl
  have habs : ∑ i, |d i - a i| = |m - b| + spectralTail hT.isHermitian s := by
    rw [← sum_add_sum_compl J (fun i ↦ |d i - a i|), hda, ← hJc]
    congr 1
    exact sum_congr rfl fun i hi ↦ by
      have hai : 0 ≤ a i := hT.eigenvalues_nonneg i
      simp [hd i (mem_compl.mp hi), abs_of_nonneg hai]
  refine ⟨D, hD, hr, hDt, ?_⟩
  rw [traceNorm_of_charpoly_diagonal (hD.isHermitian.sub hT.isHermitian) (fun i ↦ d i - a i)
    (by rw [hsub, charpoly_unitary_conjugate]), habs, ht]
  have hτ : 0 ≤ spectralTail hT.isHermitian s := by
    rw [← hJc]
    exact sum_nonneg fun i _ ↦ hT.eigenvalues_nonneg i
  rcases le_or_gt m b with hb | hb
  · rw [abs_of_nonpos (sub_nonpos.mpr hb), abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_pos (sub_pos.mpr hb), max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring


/-- For a scalar target, the spectral tail counts the missing rank. -/
theorem spectralTail_diagonal_const (u : ℝ)
    (hD : (diagonal (fun _ : N ↦ (u : ℂ))).IsHermitian) (s : ℕ) :
    spectralTail hD s = (Fintype.card N - s : ℕ) * u := by
  let e : N ≃ Fin (Fintype.card N) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hp : (diagonal (fun _ : N ↦ (u : ℂ))).charpoly =
      (diagonal (fun _ : Fin (Fintype.card N) ↦ (u : ℂ))).charpoly := by
    rw [← charpoly_reindex e, reindex_apply, submatrix_diagonal_equiv]
    rfl
  change spectralTail hD s = _
  rw [spectralTail, eigenvalues₀_of_charpoly_diagonal hD _ (antitone_const) hp,
    sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (Fintype.card N))))
    (p := fun i ↦ i.val < s)
  simp only [Fin.card_filter_val_lt, card_univ, Fintype.card_fin, not_lt] at h
  omega

/-- The spectral trace norm for a uniform target is the sum of the absolute
eigenvalue shifts used in the uniform deficit bound. -/
theorem traceNorm_sub_diagonal_const {D : Matrix N N ℂ} (hD : D.IsHermitian) (u : ℝ)
    (h : (diagonal (fun _ : N ↦ (u : ℂ))).IsHermitian) :
    traceNorm (hD.sub h) = ∑ i, |hD.eigenvalues i - u| := by
  let U := hD.eigenvectorUnitary
  have hU : (U : Matrix N N ℂ) * star (U : Matrix N N ℂ) = 1 := Unitary.coe_mul_star_self U
  have hconst : (U : Matrix N N ℂ) * diagonal (fun _ : N ↦ (u : ℂ)) *
      star (U : Matrix N N ℂ) = diagonal (fun _ : N ↦ (u : ℂ)) := by
    have he : diagonal (fun _ : N ↦ (u : ℂ)) = (u : ℂ) • (1 : Matrix N N ℂ) := by
      rw [← diagonal_one, ← diagonal_smul]
      congr 1
      funext i
      simp [smul_eq_mul]
    rw [he, mul_smul_comm, mul_one, Matrix.smul_mul, hU]
  apply traceNorm_of_charpoly_diagonal
  have he : D - diagonal (fun _ : N ↦ (u : ℂ)) =
      U * diagonal (fun i ↦ ((hD.eigenvalues i - u : ℝ) : ℂ)) * (star U : Matrix N N ℂ) := by
    conv_lhs => arg 1; rw [hD.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [Complex.ofReal_sub, ← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, hconst]
    rfl
  rw [he, charpoly_unitary_conjugate]

end TDCSG.Physics.SurplusMemory.MemoryTail

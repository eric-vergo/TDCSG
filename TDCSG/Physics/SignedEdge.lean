/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RadialScanRecords
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module

/-!
# Shortest-turn signs on the saturated tangent subsystem

Bin `i` records winding `i.val + 1`. On every saturated edge only
the upper source side is allowed. The transfer square differs from a
scalar by a rank-one term. Physical periods use pairs of half-steps.
-/

@[expose] public section

open TDCSG.Physics.RadialScan

namespace TDCSG.Physics.SignedEdge

variable {n : ℕ}

/-- Sign relative to the shortest turn for the recorded winding. -/
def phase (i : Fin (n + 1)) : ℤ := (-1) ^ (i.val + 1)

/-- Transfer with a sign for the source winding and a count of source sides. -/
def transfer (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j ↦ phase i * edge ℤ n i j

/-- The correction matrix, with all columns equal to the winding signs. -/
def rankOne (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i _ ↦ phase i

private lemma sum_phase (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma edge_phase (i : Fin (n + 1)) :
    ∑ k, phase k * edge ℤ n i k = -1 := by
  have h : ∀ k : Fin (n + 1), phase k * edge ℤ n i k =
      2 * (if k.val < i.rev.val then phase k else 0) +
      (if k = i.rev then phase k else 0) := by
    intro k
    have hlt : i.val + k.val < n ↔ k.val < i.rev.val := by
      simp only [Fin.val_rev]
      omega
    have heq : i.val + k.val = n ↔ k = i.rev := by
      simp only [Fin.ext_iff, Fin.val_rev]
      omega
    simp only [edge, ← hlt, ← heq]
    split_ifs <;> omega
  have hf : (Finset.range (n + 1)).filter (· < i.rev.val) = Finset.range i.rev.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold phase
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < i.rev.val then (-1 : ℤ) ^ (k + 1) else 0),
    ← Finset.sum_filter, hf, sum_phase, pow_succ]
  ring

private lemma phase_rev (i : Fin (n + 1)) :
    phase i * phase i.rev = -(-1 : ℤ) ^ (n + 1) := by
  unfold phase
  rw [← pow_add, show i.val + 1 + (i.rev.val + 1) = n + 1 + 1 by
    simp only [Fin.val_rev]
    omega, pow_succ]
  ring

private lemma overlap (i j : Fin (n + 1)) :
    ∑ k, phase k * edge ℤ n i k * edge ℤ n j k =
      -2 - (if i = j then phase j.rev else 0) := by
  suffices h : ∀ a b : Fin (n + 1), a ≤ b →
      ∑ k, phase k * edge ℤ n a k * edge ℤ n b k =
      -2 - (if a = b then phase b.rev else 0) by
    rcases le_or_gt i j with hij | hij
    · exact h i j hij
    · simpa only [mul_right_comm (phase _) (edge ℤ n j _) (edge ℤ n i _),
        ite_eq_right hij.ne, ite_eq_right hij.ne'] using h j i hij.le
  intro a b hab
  have h : ∀ k : Fin (n + 1), phase k * edge ℤ n a k * edge ℤ n b k =
      2 * (phase k * edge ℤ n b k) -
      (if k = b.rev then if a = b then phase k else 0 else 0) := by
    intro k
    have heq : k = b.rev ↔ b.val + k.val = n := by
      simp only [Fin.ext_iff, Fin.val_rev]
      omega
    simp only [edge, heq]
    split_ifs <;> omega
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, edge_phase,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The alternating interior cancels, leaving the same off-diagonal
contribution in each column and a parity-dependent diagonal correction. -/
theorem transfer_sq (n : ℕ) :
    transfer n ^ 2 = ((-1 : ℤ) ^ (n + 1)) • (1 : Matrix _ _ ℤ) - (2 : ℤ) • rankOne n := by
  ext i j
  rw [pow_two, Matrix.mul_apply]
  have h : ∀ k : Fin (n + 1), transfer n i k * transfer n k j =
      phase i * (phase k * edge ℤ n i k * edge ℤ n j k) := by
    intro k
    rw [show edge ℤ n j k = edge ℤ n k j by simp [edge, Nat.add_comm]]
    unfold transfer
    ring
  simp only [h, ← Finset.mul_sum, overlap, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, rankOne]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, mul_sub, phase_rev]
    ring
  · simp only [ite_eq_right hij]
    ring

theorem transfer_mul_rankOne (n : ℕ) : transfer n * rankOne n = -rankOne n := by
  ext i j
  simp only [Matrix.mul_apply, transfer, rankOne, Matrix.neg_apply, mul_assoc,
    mul_comm (edge ℤ n i _) (phase _), ← Finset.mul_sum, edge_phase, mul_neg_one]

/-- Exact powers at every physical period, including the identity at period zero. -/
theorem transfer_pow (n p : ℕ) :
    transfer n ^ (2 * p) = if Even (n + 1) then 1 - (2 * (p : ℤ)) • rankOne n
      else ((-1 : ℤ) ^ p) • (1 : Matrix _ _ ℤ) + ((-1 : ℤ) ^ p - 1) • rankOne n := by
  have h : transfer n ^ 2 * rankOne n = rankOne n := by
    rw [pow_two, mul_assoc, transfer_mul_rankOne, mul_neg, transfer_mul_rankOne, neg_neg]
  rw [pow_mul]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', ih]
    split
    next he =>
      rw [mul_sub, mul_one, Matrix.mul_smul, h, transfer_sq, he.neg_one_pow, Nat.cast_succ]
      module
    next ho =>
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, h, mul_one, transfer_sq,
        (Nat.not_even_iff_odd.mp ho).neg_one_pow, pow_succ]
      module

/-- Product of winding signs along a path, counting the source of each edge once. -/
def pathSign : {p : ℕ} → {i j : Fin (n + 1)} → SidePath n p i j → ℤ
  | 0, _, _, _ => 1
  | _ + 1, i, _, ⟨_, _, rest⟩ => phase i * pathSign rest

/-- Each side gives a separate summand, including on the final edge. -/
theorem sum_pathSign (p : ℕ) (i j : Fin (n + 1)) :
    ∑ r : SidePath n p i j, pathSign r = (transfer n ^ p) i j := by
  induction p generalizing i with
  | zero =>
    have h : ∀ r : SidePath n 0 i j, pathSign r = 1 := fun _ ↦ rfl
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_sidePath, pow_zero]
  | succ p ih =>
    refine (Fintype.sum_sigma (fun r : Σ k : Fin (n + 1), Fin (edge ℕ n i k) × SidePath n p k j ↦
      pathSign (p := p + 1) (i := i) (j := j) r)).trans ?_
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have h : (↑(edge ℕ n i k) : ℤ) = edge ℤ n i k := by
      simp only [edge]
      split_ifs <;> simp
    change (∑ _ : Fin (edge ℕ n i k), ∑ r : SidePath n p k j, phase i * pathSign r) = _
    rw [← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h]
    unfold transfer
    ring

/-- Signed sum over marked cyclic records at physical period `p`. -/
def cyclic (n p : ℕ) : ℤ := ∑ i, ∑ r : SidePath n (2 * p) i i, pathSign r

theorem cyclic_eq_trace (n p : ℕ) : cyclic n p = (transfer n ^ (2 * p)).trace := by
  simp only [cyclic, sum_pathSign, Matrix.trace, Matrix.diag_apply]

/-- Exact signed count for every positive size and every physical period. -/
theorem cyclic_eq (n p : ℕ) :
    cyclic n p = if Even (n + 1) then (n : ℤ) + 1 else 1 + n * (-1 : ℤ) ^ p := by
  have h : 2 * (rankOne n).trace = (-1 : ℤ) ^ (n + 1) - 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, rankOne, phase]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℤ) ^ (k + 1)), sum_phase]
  rw [cyclic_eq_trace, transfer_pow]
  split
  next he =>
    rw [he.neg_one_pow] at h
    have hz : (rankOne n).trace = 0 := by omega
    rw [Matrix.trace_sub, Matrix.trace_smul, hz, smul_zero, sub_zero, Matrix.trace_one]
    simp
  next ho =>
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h
    have hz : (rankOne n).trace = -1 := by omega
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hz,
      Fintype.card_fin, Nat.cast_succ]
    ring

/-- At even size the mean contribution per bin is one. The excess over this
mean on the first `b` bins detects only the parity of `b`. -/
theorem prefix_excess (p b : ℕ) (hb : b ≤ n + 1) (hn : Even (n + 1)) :
    (∑ i : Fin b, ∑ r : SidePath n (2 * p) (i.castLE hb) (i.castLE hb), pathSign r) - b =
      if Even b then 0 else 2 * (p : ℤ) := by
  have h : 2 * ∑ i : Fin b, phase (i.castLE hb) = (-1 : ℤ) ^ b - 1 := by
    simp only [phase, Fin.val_castLE]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℤ) ^ (k + 1)), sum_phase]
  simp only [sum_pathSign, transfer_pow, ite_eq_left hn, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, rankOne, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [mul_comm 2 (p : ℤ), mul_assoc, h]
  split
  next he => rw [he.neg_one_pow]; ring
  next ho => rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow]; ring

end TDCSG.Physics.SignedEdge

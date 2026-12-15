/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# A polynomial telescope for an arithmetic progression

At a tuple of integers with sum between `b - (m - 1)` and `b`, the kernels
sum to the indicator of the zero tuple. Each omits one variable and is
bounded by a binomial coefficient.
-/

open Finset Polynomial

namespace TDCSG.Walls.MaskProgression

noncomputable section

variable {m : ℕ}

private def U (t : ℤ) : ℂ[X] := if 0 < t then 1 - X else if t = 0 then 1 else 0

private def V (t : ℤ) : ℂ[X] := U t - (1 - X)

private def factor (x : Fin m → ℤ) (k : ℕ) (i : Fin m) : ℂ[X] :=
  if i.val < k then V (x i) else U (x i)

private def knot (x : Fin m → ℤ) (j : Fin m) : ℂ[X] :=
  ∏ i ∈ univ.erase j, factor x j.val i

private theorem telescope (x : Fin m → ℤ) :
    (∑ j, knot x j) * (1 - X) = (∏ i, U (x i)) - ∏ i, V (x i) := by
  let P (k : ℕ) := ∏ i, factor x k i
  have step (j : Fin m) : knot x j * (1 - X) = P j.val - P (j.val + 1) := by
    have he : ∏ i ∈ univ.erase j, factor x (j.val + 1) i = knot x j := by
      refine prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (mem_erase.mp hi).1
      simp only [factor, show i.val < j.val + 1 ↔ i.val < j.val by omega]
    unfold P
    rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ (factor x (j.val + 1))
      (mem_univ j), he]
    change _ = knot x j * _ - knot x j * _
    rw [← mul_sub]
    simp [factor, V]
  have hm : P m = ∏ i, V (x i) := prod_congr rfl fun i _ ↦ ite_eq_left i.isLt
  rw [sum_mul, sum_congr rfl (fun j _ ↦ step j),
    Fin.sum_univ_eq_sum_range (fun k ↦ P k - P (k + 1)), sum_range_sub', hm]
  simp [P, factor]

private theorem partial_coeff (p : ℂ[X]) (b : ℕ) :
    ∑ i ∈ range (b + 1), (p * (1 - X)).coeff i = p.coeff b := by
  induction b with
  | zero => simp [mul_sub]
  | succ b ih =>
    rw [sum_range_succ, ih, mul_sub, mul_one, coeff_sub, coeff_mul_X, add_sub_cancel]

private theorem coeff_U (x : Fin m → ℤ) (a b : Fin m)
    (hx : ∑ i, x i = (b.val : ℤ) - a.val) :
    ∑ k ∈ range (b.val + 1), (∏ i, U (x i)).coeff k =
      if ∀ i, x i = 0 then 1 else 0 := by
  have hd : (∏ i, U (x i)).natDegree ≤ b.val := by
    by_cases hn : ∀ i, 0 ≤ x i
    · apply (natDegree_prod_le ..).trans
      have h : ∑ i, ((U (x i)).natDegree : ℤ) ≤ ∑ i, x i := by
        refine sum_le_sum fun i _ ↦ ?_
        rcases (hn i).eq_or_lt with hi | hi
        · simp [← hi, U]
        · rw [U, ite_eq_left hi]
          have hu : (1 - X : ℂ[X]).natDegree ≤ 1 :=
            (natDegree_sub_le ..).trans (by simp)
          omega
      rw [← Nat.cast_sum] at h
      omega
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (show U (x i) = 0 by simp [U, hi.not_gt, hi.ne])]
    simp
  have he := eval_eq_sum_range' (Nat.lt_succ_of_le hd) (1 : ℂ)
  simp only [one_pow, mul_one] at he
  rw [← he, eval_prod]
  split
  · next h => simp [h, U]
  · next h =>
      push Not at h
      obtain ⟨i, hi⟩ := h
      apply prod_eq_zero (mem_univ i)
      unfold U
      simp [hi]
      split <;> simp

private theorem coeff_V (x : Fin m → ℤ) (a b : Fin m)
    (hx : ∑ i, x i = (b.val : ℤ) - a.val) :
    ∑ k ∈ range (b.val + 1), (∏ i, V (x i)).coeff k = 0 := by
  let n (i : Fin m) := (1 + x i).toNat
  have hd : X ^ (∑ i, n i) ∣ ∏ i, V (x i) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
    rcases lt_trichotomy (x i) 0 with hi | hi | hi
    · simp [n, show (1 + x i).toNat = 0 by omega]
    · simp [n, hi, U, V]
    · simp [V, U, hi]
  have hn : ∑ i, (1 + x i) ≤ ∑ i, (n i : ℤ) :=
    sum_le_sum fun i _ ↦ by unfold n; omega
  rw [← Nat.cast_sum, sum_add_distrib, hx, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hn
  refine sum_eq_zero fun k hk ↦ X_pow_dvd_iff.mp hd k ?_
  rw [mem_range] at hk
  omega

private theorem factor_cases (x : Fin m → ℤ) (k : ℕ) (i : Fin m) :
    factor x k i = 0 ∨ factor x k i = 1 ∨ factor x k i = X ∨
      factor x k i = 1 - X ∨ factor x k i = -(1 - X) := by
  unfold factor V U
  split_ifs <;> simp

private theorem coeff_product (x : Fin m → ℤ) (k : ℕ) (s : Finset (Fin m)) (b : ℕ) :
    ‖(∏ i ∈ s, factor x k i).coeff b‖ ≤ (s.card.choose b : ℝ) := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    cases b <;> simp [coeff_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, mul_comm]
    let p := ∏ j ∈ s, factor x k j
    have h : ‖(p * (1 - X)).coeff b‖ ≤ ((s.card + 1).choose b : ℝ) := by
      rw [mul_sub, mul_one, coeff_sub]
      cases b with
      | zero => simpa [p] using ih 0
      | succ b =>
        rw [coeff_mul_X, Nat.choose_succ_succ, Nat.cast_add, add_comm ((s.card.choose b : ℝ))]
        exact (norm_sub_le ..).trans (add_le_add (ih (b+1)) (ih b))
    rcases factor_cases x k i with he | he | he | he | he
    · simp [he]
    · rw [he, mul_one]
      exact (ih b).trans (Nat.cast_le.mpr (Nat.choose_le_succ _ _))
    · rw [he]
      cases b with
      | zero => simp
      | succ b =>
        rw [coeff_mul_X, Nat.choose_succ_succ, Nat.cast_add]
        exact (ih b).trans (le_add_of_nonneg_right (by positivity))
    · rw [he]
      exact h
    · rw [he, mul_neg, coeff_neg, norm_neg]
      exact h

/-- The coefficient at `b` of the product with the factor at `j` omitted. -/
public def kernel (b j : Fin m) (x : Fin m → ℤ) : ℂ :=
  (knot x j).coeff b.val

/-- Omitting the factor at `j` removes all dependence on the entry there. -/
public theorem kernel_congr (b j : Fin m) {x y : Fin m → ℤ}
    (h : ∀ i, i ≠ j → x i = y i) : kernel b j x = kernel b j y := by
  have he : knot x j = knot y j := by
    refine prod_congr rfl fun i hi ↦ ?_
    simp [factor, h i (mem_erase.mp hi).1]
  rw [kernel, kernel, he]

/-- Each factor can only contribute at degrees zero and one. -/
public theorem kernel_bound (b j : Fin m) (x : Fin m → ℤ) :
    ‖kernel b j x‖ ≤ ((m - 1).choose b.val : ℝ) := by
  simpa [kernel, knot] using coeff_product x j.val (univ.erase j) b.val

/-- The sum of the kernels isolates the zero tuple on each required hyperplane. -/
public theorem kernel_sum (a b : Fin m) (x : Fin m → ℤ)
    (hx : ∑ i, x i = (b.val : ℤ) - a.val) :
    ∑ j, kernel b j x = if ∀ i, x i = 0 then 1 else 0 := by
  unfold kernel
  rw [← finsetSum_coeff, ← partial_coeff, telescope]
  simp only [coeff_sub, sum_sub_distrib, coeff_U x a b hx, coeff_V x a b hx, sub_zero]

end

end TDCSG.Walls.MaskProgression

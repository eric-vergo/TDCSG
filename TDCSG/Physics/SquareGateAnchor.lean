/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareGateCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The terminal condition from a second-period anchor
-/

@[expose] public section

namespace TDCSG.Physics.RadialScan.SquareGate

open Finset

noncomputable section

variable {n : ℕ}

/-- Denominator of the terminal prefix in the backward recurrence. -/
def denom (n : ℕ) : ℝ := 4 * (n : ℝ) - 1 + (-1 / 3 : ℝ) ^ (n - 1)

/-- Worst-case error in the sum of all weights except the last. -/
def terminalLoss (n : ℕ) : ℝ := (4 * (n : ℝ) + 2) / denom n

/-- Exact minimax amplification for `n + 1` bins. -/
def loss (n : ℕ) : ℝ := 1 + 4 * terminalLoss n

private lemma tail_bound (k : ℕ) : |(-1 / 3 : ℝ) ^ k| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (by norm_num)

theorem denom_pos (hn : 1 ≤ n) : 0 < denom n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold denom
  linarith [(abs_le.mp (tail_bound (n - 1))).1]

theorem one_lt_terminalLoss (hn : 1 ≤ n) : 1 < terminalLoss n := by
  rw [terminalLoss, lt_div_iff₀ (denom_pos hn)]
  unfold denom
  linarith [(abs_le.mp (tail_bound (n - 1))).2]

/-- A quantitative approach to five from above. -/
theorem loss_bounds (hn : 1 ≤ n) : 5 < loss n ∧ loss n ≤ 5 + 8 / (n : ℝ) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  constructor
  · unfold loss
    linarith [one_lt_terminalLoss hn]
  have hlo : 2 * (n : ℝ) ≤ denom n := by
    unfold denom
    linarith [(abs_le.mp (tail_bound (n - 1))).1]
  have hh : terminalLoss n ≤ 1 + 2 / (n : ℝ) := by
    rw [terminalLoss, div_le_iff₀ (denom_pos hn), add_mul, one_mul]
    have h : (4 : ℝ) ≤ 2 / n * denom n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    unfold denom at *
    linarith [(abs_le.mp (tail_bound (n - 1))).1]
  unfold loss
  rw [div_eq_mul_inv] at hh ⊢
  linarith

theorem loss_three : loss 3 = 151 / 25 := by
  norm_num [loss, terminalLoss, denom]

theorem loss_le (hn : 3 ≤ n) : loss n ≤ 151 / 25 := by
  rcases hn.eq_or_lt with rfl | h
  · exact loss_three.le
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast h
  have ht : |(-1 / 3 : ℝ) ^ (n - 1)| ≤ 1 / 27 := by
    rw [abs_pow]
    refine (pow_le_pow_of_le_one (abs_nonneg _) (by norm_num) (show 3 ≤ n - 1 by omega)).trans ?_
    norm_num
  have hh : terminalLoss n ≤ 63 / 50 := by
    rw [terminalLoss, div_le_iff₀ (denom_pos (by omega))]
    unfold denom
    linarith [(abs_le.mp ht).1]
  unfold loss
  linarith

/-- Coefficients on first differences after eliminating the weighted prefix sum. -/
def beta (k : ℕ) : ℝ := 4 * (k : ℝ) + 1 - (-1 / 3 : ℝ) ^ k

private lemma beta_step (k : ℕ) : 3 * beta (k + 1) + beta k = 16 * ((k : ℝ) + 1) := by
  rw [beta, beta, Nat.cast_succ, pow_succ]
  ring

private lemma beta_increasing (k : ℕ) : 0 < beta (k + 1) - beta k := by
  rw [beta, beta, Nat.cast_succ]
  linarith [(abs_le.mp (tail_bound (k + 1))).2, (abs_le.mp (tail_bound k)).1]

private lemma lead_pos (hn : 1 ≤ n) : 0 < 4 * (n : ℝ) + 1 - beta (n - 1) := by
  rw [beta, Nat.cast_sub hn, Nat.cast_one]
  linarith [(abs_le.mp (tail_bound (n - 1))).1]

/-- Linear combination of the raw first-period counts, with positive coefficients. -/
def correction (n : ℕ) (Y : ℕ → ℝ) : ℝ :=
  (4 * (n : ℝ) + 1 - beta (n - 1)) * Y 1 +
    ∑ i ∈ range (n - 1), (beta (i + 1) - beta i) * Y (n - i)

theorem correction_const (hn : 1 ≤ n) {Y : ℕ → ℝ} {c : ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ n → Y j = c) : correction n Y = (4 * (n : ℝ) + 1) * c := by
  rw [correction, h 1 le_rfl hn]
  have hs : (∑ i ∈ range (n - 1), (beta (i + 1) - beta i) * Y (n - i)) =
      (∑ i ∈ range (n - 1), (beta (i + 1) - beta i)) * c := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [h _ (by have := mem_range.mp hi; omega) (Nat.sub_le ..)]
  rw [hs, sum_range_sub, show beta 0 = 0 by norm_num [beta]]
  ring

theorem correction_bound (hn : 1 ≤ n) {Y : ℕ → ℝ} {ε : ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ n → |Y j| ≤ ε) :
    |correction n Y| ≤ (4 * (n : ℝ) + 1) * ε := by
  rw [← correction_const hn (Y := fun _ ↦ ε) (fun _ _ _ ↦ rfl)]
  unfold correction
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (lead_pos hn)]
    exact mul_le_mul_of_nonneg_left (h 1 le_rfl hn) (lead_pos hn).le
  · refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_of_pos (beta_increasing i)]
    exact mul_le_mul_of_nonneg_left (h _ (by have := mem_range.mp hi; omega) (Nat.sub_le ..))
      (beta_increasing i).le

/-- Terminal condition for backward recovery from the second-period anchor. -/
theorem terminal (w : Fin (n + 1) → ℝ) (hn : 1 ≤ n) :
    gatedCount 1 w 1 = correction n (fun j ↦ gatedCount j w 0) + denom n * prefixSum w n := by
  let F (i : ℕ) := beta i * (gatedCount (n - i) w 0 + prefixSum w (i + 1))
  have hsum : (∑ i ∈ range (n - 1), (beta (i + 1) - beta i) * gatedCount (n - i) w 0) =
      F (n - 1) - F 0 + ∑ i ∈ range (n - 1), 16 * ((i : ℝ) + 1) * prefixSum w (i + 1) := by
    rw [← sum_range_sub, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    have hd := first_difference w (i + 1) (by omega)
    rw [show n + 1 - (i + 1) = n - i by omega] at hd
    dsimp only [F]
    rw [← beta_step, show gatedCount (n - i) w 0 = _ from sub_eq_iff_eq_add.mp hd]
    ring
  rw [second_period w hn, correction, hsum]
  dsimp only [F]
  rw [show beta 0 = 0 by norm_num [beta], Nat.sub_add_cancel hn,
    show n - (n - 1) = 1 by omega, beta, Nat.cast_sub hn, Nat.cast_one, denom]
  ring

end

end TDCSG.Physics.RadialScan.SquareGate

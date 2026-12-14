/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Uniform finite-size estimates for collective memory

The Hamming deletion and the erased-letter features consume two factors of
`m ^ e`. This module turns the combinatorial bounds into a uniform multiplicative
estimate without taking logarithms.
-/

@[expose] public section

namespace TDCSG.Physics.CollectiveMemory

open Finset

/-- Upper bound on a radius-`e` Hamming ball over `k` letters. -/
def ballSize (m k e : ℕ) : ℕ :=
  ∑ j ∈ range (e + 1), m.choose j * (k - 1) ^ j

/-- Number of erased-letter and omitted-letter indicator events. -/
def featureCount (m k e : ℕ) : ℕ :=
  ∑ j ∈ range (e + 1), m.choose j * k ^ j * 2 ^ j

private theorem choose_sum_le (m e : ℕ) (h : e ≤ m) :
    (∑ j ∈ range (e + 1), m.choose j) ≤ 2 ^ m := by
  rw [← Nat.sum_range_choose m]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- Uniform Hamming estimate used for the factorial alphabet. -/
theorem ballSize_le {m k e : ℕ} (hm : 0 < m) (hk : k ≤ m) (he : e ≤ m) :
    ballSize m k e ≤ 2 ^ m * m ^ e := by
  unfold ballSize
  trans (∑ j ∈ range (e + 1), m.choose j * m ^ e)
  · apply Finset.sum_le_sum
    intro j hj
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right hm (by simpa only [mem_range, Nat.lt_succ_iff] using hj))
  · rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (choose_sum_le m e he)

/-- Uniform feature estimate, including the erased letters' disappearance bits. -/
theorem featureCount_le {m k e : ℕ} (hm : 0 < m) (hk : k ≤ m) (he : e ≤ m) :
    featureCount m k e ≤ 2 ^ (m + e) * m ^ e := by
  unfold featureCount
  trans (∑ j ∈ range (e + 1), m.choose j * (m ^ e * 2 ^ e))
  · apply Finset.sum_le_sum
    intro j hj
    have hje : j ≤ e := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right hm hje))
      (Nat.pow_le_pow_right (by decide) hje))
  · rw [← Finset.sum_mul, pow_add, show (2 ^ m * 2 ^ e) * m ^ e =
      2 ^ m * (m ^ e * 2 ^ e) by ac_rfl]
    exact Nat.mul_le_mul_right _ (choose_sum_le m e he)

private theorem pow_le_ascFactorial (m n : ℕ) : m ^ n ≤ (m + 1).ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- The factorial loses at most a factor of `2 ^ (2 * m)` from `m ^ m`. -/
theorem power_le_factorial (m : ℕ) : m ^ m ≤ 2 ^ (2 * m) * m.factorial := by
  refine (pow_le_ascFactorial m m).trans ?_
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.mul_comm (2 ^ (2 * m)), two_mul]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (m + m) m)

/-- A Hamming and feature partition of the factorial sector gives the uniform
lower bound. The hypothesis is the cardinality certificate `m! ≤ K * V * D`. -/
theorem rate_lower {m e K : ℕ} (hm : 0 < m) (he : 2 * e ≤ m)
    (hK : m.factorial ≤ K * ballSize m m e * featureCount m m e) :
    m ^ (m - 2 * e) ≤ 2 ^ (4 * m + e) * K := by
  have hem : e ≤ m := by omega
  have h := (power_le_factorial m).trans (Nat.mul_le_mul_left _ hK)
  have hh := h.trans (Nat.mul_le_mul_left (2 ^ (2 * m))
    (Nat.mul_le_mul (Nat.mul_le_mul_left K (ballSize_le hm le_rfl hem))
      (featureCount_le hm le_rfl hem)))
  have hsplit : m = m - 2 * e + (e + e) := by omega
  conv at hh =>
    lhs
    arg 2
    rw [hsplit]
  rw [pow_add] at hh
  have hr : 2 ^ (2 * m) * (K * (2 ^ m * m ^ e) * (2 ^ (m + e) * m ^ e)) =
      (2 ^ (4 * m + e) * K) * m ^ (e + e) := by
    rw [show 4 * m + e = 2 * m + m + (m + e) by omega]
    simp only [pow_add]
    ac_rfl
  rw [hr] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hm _)

end TDCSG.Physics.CollectiveMemory

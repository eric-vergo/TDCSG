/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PulseDurationEdges
public import TDCSG.Walls.PulseDurationDisk
public import TDCSG.Walls.PulseDurationShift

/-!
# Sharp duration for period identification

For unknown period in `[3,K]`, arbitrary pulse width and phase, the first `duration K t` bits
identify the period despite `t` substitutions. A witness one tick earlier uses adjacent
periods for exact data and a period with its double for noisy data.
-/

@[expose] public section

namespace TDCSG.Walls.PulseDuration

open Finset

variable {K n a t L : ℕ}

/-- One marked site in each cycle. -/
def spike (n a i : ℕ) : Bool := decide (i % n = a)

/-- Both directed transitions are present, even if the mark ends a cycle. -/
theorem spike_pulse (ha : 0 < a) (hn : a < n) : Pulse n (spike n a) := by
  have step (i : ℕ) : spike n a (i + 1) = true ↔ i % n = a - 1 := by
    simp only [spike, decide_eq_true_eq]
    rw [← Nat.mod_add_mod]
    have := Nat.mod_lt i (by omega : 0 < n)
    by_cases h : i % n + 1 < n
    · rw [Nat.mod_eq_of_lt h]; omega
    rw [show i % n + 1 = n by omega, Nat.mod_self]
    omega
  intro c
  cases c with
  | false =>
    refine ⟨a, hn, fun i ↦ ?_⟩
    rw [edge, ne_eq, Bool.not_eq_false, ← Bool.not_eq_true, step]
    simp only [spike, decide_eq_true_eq]
    omega
  | true =>
    refine ⟨a - 1, by omega, fun i ↦ ?_⟩
    rw [edge, step]
    simp only [spike, ne_eq, decide_eq_true_eq]
    omega

private theorem adjacent (hn : 3 ≤ n) (hl : L < 2 * n) :
    errors L (spike n (n - 1)) (spike (n + 1) (n - 1)) = 0 := by
  apply card_filter_eq_zero_iff.mpr
  intro i hi
  have := mem_range.mp hi
  simp only [not_not, spike]
  by_cases h : i < n
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : i < n + 1)]
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ i), Nat.mod_eq_of_lt (by omega : i - n < n)]
  by_cases h' : i < n + 1
  · rw [Nat.mod_eq_of_lt h']
    simp [show i - n ≠ n - 1 by omega, show i ≠ n - 1 by omega]
  rw [Nat.mod_eq_sub_mod (by omega : n + 1 ≤ i),
    Nat.mod_eq_of_lt (by omega : i - (n + 1) < n + 1)]
  simp [show i - n ≠ n - 1 by omega, show i - (n + 1) ≠ n - 1 by omega]

private theorem double (hn : 3 ≤ n) (hl : L < (2 * t + 1) * (2 * n)) :
    errors L (spike n (n - 1)) (spike (2 * n) (n - 1)) ≤ 2 * t := by
  let P := fun i : ℕ ↦ spike n (n - 1) i ≠ spike (2 * n) (n - 1) i
  have he (i : ℕ) : P i ↔ i % (2 * n) = 2 * n - 1 := by
    unfold P spike
    rw [← Nat.mod_mod_of_dvd i (dvd_mul_left n 2)]
    have := Nat.mod_lt i (by omega : 0 < 2 * n)
    by_cases h : i % (2 * n) < n
    · rw [Nat.mod_eq_of_lt h]
      simp [show i % (2 * n) ≠ 2 * n - 1 by omega]
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ i % (2 * n)),
      Nat.mod_eq_of_lt (by omega : i % (2 * n) - n < n)]
    simp [show i % (2 * n) ≠ n - 1 by omega]
    omega
  let s := 2 * t * (2 * n) + (2 * n - 1)
  have hs : (2 * t + 1) * (2 * n) = s + 1 := by unfold s; rw [Nat.succ_mul]; omega
  have hc := count_period (by omega : 2 * n - 1 < 2 * n) he (2 * t + 1)
  have hp : P s := by
    rw [he]
    unfold s
    rw [Nat.mul_comm (2 * t), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hs, count_sum, sum_range_succ, ← count_sum, ite_eq_left hp] at hc
  exact (count_mono (by omega : L ≤ s) P).trans (by omega)

/-- A collision occurs at every smaller length. -/
theorem obstruction (hK : 6 ≤ K) (hl : L < duration K t) : ¬Identifies K t L := by
  intro h
  unfold duration at hl
  split at hl
  · have hh := adjacent (n := K - 1) (L := L) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hh
    obtain ⟨_, hx, hy⟩ := common_record_iff (t := t) |>.mpr (hh.le.trans (Nat.zero_le _))
    exact h (n := K - 1) (m := K) (by omega) (by omega) le_rfl
      (spike_pulse (by omega) (by omega)) (spike_pulse (by omega) (by omega)) hx hy
  · obtain ⟨_, hx, hy⟩ := common_record_iff.mpr (double (by omega) hl)
    exact h (n := K / 2) (m := 2 * (K / 2)) (by omega) (by omega) (by omega)
      (spike_pulse (by omega) (by omega)) (spike_pulse (by omega) (by omega)) hx hy

/-- Exact minimum number of consecutive ticks needed for unique period recovery. -/
theorem identifies_iff (hK : 6 ≤ K) : Identifies K t L ↔ duration K t ≤ L := by
  refine ⟨fun h ↦ le_of_not_gt fun hl ↦ obstruction hK hl h, ?_⟩
  intro hl n m hn hnm hm x y z hx hy ha hb
  have hu := (errors_mono hl x y).trans (common_record_iff.mp ⟨z, ha, hb⟩)
  unfold duration at hu
  split at hu
  · have := clean hn hnm hm hx hy
    omega
  · have := noisy hK (by omega : 3 ≤ 2 * t + 1) hnm hm hx hy
    omega

end TDCSG.Walls.PulseDuration

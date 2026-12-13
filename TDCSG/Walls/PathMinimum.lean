/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.Path
public import TDCSG.Walls.SwitchMinimum

/-!
# Golden minima at a run budget

When the pair budget lies between two consecutive Fibonacci thresholds, the
only nonzero displacements at or inside the golden radius are the ten signed
roots at the corresponding scale. Their least number of run pairs is exactly the
lower threshold.
-/

@[expose] public section

open TDCSG.Family TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Exterior

/-- A literal paired-run word reaching a given sum-zero label spends at least
that label's switch length in runs, even when a run has more than five letters. -/
theorem RunPairs.switchLength_le {allowed : ℕ → Prop} {start w : List Letter} {m : ℕ}
    {a : Label} (h : RunPairs allowed start m w) (ha : weight a = 0)
    (he : pull 5 w .a = pull 5 start .a + 2 * proj a) :
    switchLength a ≤ 2 * m := by
  obtain ⟨b, hb, hlen, he'⟩ := h.exists_label
  have hp : proj a = proj b := by linear_combination (he' - he) / 2
  rwa [eq_of_weight_proj (ha.trans hb.symm) hp]

/-- At a Fibonacci run budget, the closed ball of the golden radius contains
precisely the signed golden roots among the nonzero reachable labels. -/
theorem runPairs_minimum_iff (k m : ℕ) (a : Label) (ha : weight a = 0) (hne : a ≠ 0)
    (hlo : Nat.fib (k + 2) ≤ m) (hhi : m < Nat.fib (k + 3)) :
    (∃ n ≤ m, ∃ w, RunPairs (· ≤ 5) [] n w ∧
      pull 5 w .a = -1 + 2 * proj a ∧ ‖pull 5 w .a - (-1)‖ ≤
        2 * (shortChord * (φ - 1) ^ k)) ↔ IsGoldenRoot k a := by
  have hnil : pull 5 [] .a = -1 := rfl
  have hradius : ‖(-1 + 2 * proj a) - (-1)‖ = 2 * ‖proj a‖ := by
    rw [show (-1 + 2 * proj a) - (-1) = 2 * proj a by ring, norm_mul, Complex.norm_ofNat]
  rw [← switch_minimum_iff k m a ha hne hlo hhi]
  constructor
  · rintro ⟨n, hn, w, hw, he, hd⟩
    rw [he, hradius] at hd
    rw [← hnil] at he
    exact ⟨(hw.switchLength_le ha he).trans (by omega), by linarith⟩
  · rintro ⟨hlen, hd⟩
    obtain ⟨n, w, hw, hcost, he⟩ := exists_runPairs_of_label [] a ha
    rw [hnil] at he
    refine ⟨n, by omega, w, hw, he, ?_⟩
    rw [he, hradius]
    linarith

/-- The exact least cost of any signed golden root, measured in run pairs. -/
theorem goldenRoot_runPairs_minimal {k : ℕ} {a : Label} (h : IsGoldenRoot k a)
    (ha : weight a = 0) (start : List Letter) :
    (∃ w, RunPairs (· ≤ 5) start (Nat.fib (k + 2)) w ∧
      pull 5 w .a = pull 5 start .a + 2 * proj a) ∧
    ∀ (allowed : ℕ → Prop) (m : ℕ) (w : List Letter), RunPairs allowed start m w →
      pull 5 w .a = pull 5 start .a + 2 * proj a → Nat.fib (k + 2) ≤ m := by
  have hlen := h.switchLength_eq
  constructor
  · obtain ⟨n, w, hw, hc, he⟩ := exists_runPairs_of_label start a ha
    obtain rfl : n = Nat.fib (k + 2) := by omega
    exact ⟨w, hw, he⟩
  · intro allowed m w hw he
    have := hw.switchLength_le ha he
    omega

end TDCSG.Exterior

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.Path
public import TDCSG.Walls.WindowPattern

/-!
# Stabilization for finite run budgets

The observation coordinate is obtained by centring the physical test at the
initial left centre and dividing its displacement by `2 * (φ - 1)^k`.
-/

@[expose] public section

open Filter TDCSG.Family TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Exterior

/-- Observation coordinates for the terminal left tests of words with a pair budget
`m`. A witness prefix `w` is followed by the test letter `.a`, so the whole
word has `2 * n` switches when `w` uses `n` complete run pairs. -/
def runPairPattern (k m : ℕ) : Set ℂ :=
  {z | ∃ n ≤ m, ∃ w, RunPairs (· ≤ 5) [] n w ∧
    pull 5 w .a = -1 + 2 * (((φ : ℂ) - 1) ^ k * z)}

/-- Each observation comes from a test in the word obtained by appending the
terminal left letter to its realizing prefix. -/
theorem mem_runPairPattern_terminal_wall {k m : ℕ} {z : ℂ} (hz : z ∈ runPairPattern k m) :
    ∃ n ≤ m, ∃ w, RunPairs (· ≤ 5) [] n w ∧
      -1 + 2 * (((φ : ℂ) - 1) ^ k * z) ∈ walls 5 (w ++ [.a]) := by
  obtain ⟨n, hn, w, hw, he⟩ := hz
  exact ⟨n, hn, w, hw, w, .a, [], rfl, he⟩

/-- The normalized terminal tests are exactly the normalized lattice projections
with the corresponding switch-length bound. -/
theorem mem_runPairPattern_iff (k m : ℕ) (z : ℂ) :
    z ∈ runPairPattern k m ↔
      ∃ a : Label, weight a = 0 ∧ proj a = ((φ : ℂ) - 1) ^ k * z ∧
        switchLength a ≤ 2 * m := by
  change (∃ n ≤ m, ∃ w, RunPairs (· ≤ 5) [] n w ∧
    pull 5 w .a = -1 + 2 * (((φ : ℂ) - 1) ^ k * z)) ↔ _
  rw [exists_runPairs_pull_iff]
  constructor
  · rintro ⟨a, ha, hlen, he⟩
    exact ⟨a, ha, by linear_combination -he / 2, hlen⟩
  · rintro ⟨a, ha, hproj, hlen⟩
    exact ⟨a, ha, hlen, by rw [hproj]⟩

/-- The normalized terminal tests at Fibonacci pair budgets stabilize on each
bounded closed observation window. -/
theorem eventually_runPairPattern_eq (R : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      runPairPattern k (Nat.fib (k + 2)) ∩ Metric.closedBall 0 R =
        switchLimit ∩ Metric.closedBall 0 R := by
  filter_upwards [eventually_switchPattern_eq R] with k hk
  have he : runPairPattern k (Nat.fib (k + 2)) = switchPattern k :=
    Set.ext fun z ↦ mem_runPairPattern_iff k _ z
  rw [he, hk]

/-- The normalized terminal tests also stabilize for the pair budget obtained by
multiplying the Fibonacci budget by three halves and rounding down. -/
theorem eventually_thirdRunPairPattern_eq (R : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      runPairPattern k (3 * Nat.fib (k + 2) / 2) ∩ Metric.closedBall 0 R =
        thirdSwitchLimit ∩ Metric.closedBall 0 R := by
  filter_upwards [eventually_thirdSwitchPattern_eq R] with k hk
  have he : runPairPattern k (3 * Nat.fib (k + 2) / 2) = thirdSwitchPattern k :=
    Set.ext fun z ↦ mem_runPairPattern_iff k _ z
  rw [he, hk]

/-- Stabilization holds for every nonnegative rational multiple of the Fibonacci
pair budget, rounded down. -/
theorem eventually_rationalRunPairPattern_eq (p q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      runPairPattern k (p * Nat.fib (k + 2) / q) ∩ Metric.closedBall 0 R =
        rationalSwitchLimit p q ∩ Metric.closedBall 0 R := by
  filter_upwards [eventually_rationalSwitchPattern_eq p q hq R] with k hk
  have he : runPairPattern k (p * Nat.fib (k + 2) / q) = rationalSwitchPattern p q k :=
    Set.ext fun z ↦ mem_runPairPattern_iff k _ z
  rw [he, hk]

end TDCSG.Exterior

end

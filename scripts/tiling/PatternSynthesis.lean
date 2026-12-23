/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling.PatternSynthesis

/-! # Downstream checks on path length, installed lists and control periods -/

open Set Metric TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Physics
open TDCSG.Suspension TDCSG.Supercritical TDCSG.Tiling.PatternSynthesis TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.AdaptiveRow

namespace PatternSynthesis

variable {m : ℕ} {r : ℝ} {E : Set ℂ}

/-- Every selected bit fits in a single legal finite word, even after skipping a prefix. -/
theorem one_path (hm : 0 < m) :
    ∃ k > 0, ∀ N : ℕ, ∃ (s : Fin (2 * m) → ℕ) (L : ℕ),
      Reads m k s (Fibonacci.record 0) ∧ (∀ i (j : Fin m), s i + j.val * k ∈ Ico N L) ∧
      WordValid 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase 0) L)
        (fiveChord.point (fiveChord.phase 0)) (fiveChord.point (fiveChord.phase 0)) := by
  obtain ⟨k, hk, -, hs⟩ := fivefold hm
  refine ⟨k, hk, fun N ↦ ?_⟩
  obtain ⟨s, hn, he⟩ := hs N
  refine ⟨s, Finset.univ.sup s + m * k, he, fun i j ↦ ?_,
    Fibonacci.path_valid (by norm_num) _⟩
  exact ⟨(hn i).trans (Nat.le_add_right _ _),
    Nat.add_lt_add_of_le_of_lt (Finset.le_sup (Finset.mem_univ i))
      (Nat.mul_lt_mul_of_pos_right j.isLt hk)⟩

/-- At powers of two one extra query beyond the half-table depth is necessary and sufficient. -/
theorem power_two (d : ℕ) (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) :
    ∃ u : Fin (2 ^ d) → ℂ, Installed r E u ∧
      ∀ l : ℕ, (∃ t : Tree E l, t.Uses u ∧ ∀ i : Fin (2 * 2 ^ d),
        ∀ z ∈ closedBall (seed i) (width r (2 * 2 ^ d)), t.run (sample z 0 r) = i.val) ↔
          d + 1 ≤ l := by
  obtain ⟨a, -, h⟩ := install hr hE (2 ^ d)
  refine ⟨_, h, fun l ↦ ?_⟩
  rw [h.depth_iff hr (by positivity), ← pow_succ', Nat.pow_le_pow_iff_right (by decide : 1 < 2)]

/-- Minimize over slope, phase, stride and all starting times. -/
theorem least_period (hm : 2 ≤ m) :
    IsLeast {p : ℕ | 0 < p ∧ ∃ a ∈ Icc (0 : ℝ) 1, ∃ x k s,
      Function.Periodic (bit a x) p ∧ Reads m k s (bit a x)} (2 * m + 1) := by
  refine ⟨⟨by omega, slope m, ?_, 0, 2, start, periodic m, periodic_table (by omega)⟩, ?_⟩
  · unfold TDCSG.Tiling.PatternSynthesis.slope
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  · rintro p ⟨hp, a, ha, x, k, s, hw, h⟩
    exact h.mechanical_period hm ha hw hp

end PatternSynthesis

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open TDCSG.Walls TriangleFilter

namespace TriangleUniformGridTests

/-- The smallest tap and the triangle gap can degenerate independently
subject to the ordering constraint. One constant covers the whole family. -/
theorem shrinking : ∃ K : ℝ, 0 < K ∧ ∀ c g : ℝ, 0 < g → g ≤ c → c ≤ 1 / 4 →
    ∀ k L : ℕ, ∀ hL : 0 < L, 8 * 2 ^ k ≤ L →
      let n : ℝ := (2 ^ k : ℕ)
      let u : ℂ := ((1 - g) / 2 : ℝ)
      let v : ℂ := -(((1 + g) / 2 - c : ℝ) : ℂ)
      let w : ℂ := c * Complex.I
      n * (1 + √(n * c) + n * √(c * g)) *
        ∑ j ∈ grid L, ‖sample hL j (remainder (symbol u v w) (dual u v w) k)‖ ≤ K * L ^ 2 := by
  obtain ⟨K, hk, h⟩ := TriangleUniform.mean
  refine ⟨K, hk, ?_⟩
  intro c g hg hgc hc k L hL hnL n u v w
  have hu : ‖u‖ = (1 - g) / 2 := by
    unfold u
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hv : ‖v‖ = (1 + g) / 2 - c := by
    unfold v
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hw : ‖w‖ = c := by simp [w, abs_of_pos (hg.trans_le hgc)]
  have he := h (hg.trans_le hgc) (by linarith) (by linarith) (by linarith) (by ring)
    hu hv hw k L hL hnL
  rwa [show (1 + g) / 2 - c + c - (1 - g) / 2 = g by ring] at he

/-- An exact zero survives on every grid. For this fixed triangle,
a bound by a constant times the grid area forces linear sampling in the scale. -/
theorem undersampling : ∃ u v w : ℂ, ‖u‖ = 1 / 3 ∧ ‖v‖ = 1 / 3 ∧ ‖w‖ = 1 / 3 ∧
    ∀ k L : ℕ, ∀ hL : 0 < L,
      let n : ℝ := (2 ^ k : ℕ)
      n ^ 2 / 3 ≤ n * (1 + √(n * (1 / 3)) + n * √(1 / 3 * (1 / 3))) *
        ∑ j ∈ grid L, ‖sample hL j (remainder (symbol u v w) (dual u v w) k)‖ := by
  obtain ⟨u, v, w, hu, hv, hw, hz⟩ :=
    cancellation (a := 1 / 3) (b := 1 / 3) (c := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, v, w, hu, hv, hw, ?_⟩
  intro k L hL n
  have hp : sample hL (0, 0) (symbol u v w) = 0 := by simp [sample, symbol_ev, root, hz]
  have ht : sample hL (0, 0) (low (symbol u v w) (dual u v w) k) = 1 := by
    clear n
    induction k with
    | zero => simp [low]
    | succ k ih => simp [low, hp, ih]
  have hsum : 1 ≤ ∑ j ∈ grid L, ‖sample hL j (remainder (symbol u v w) (dual u v w) k)‖ := by
    have hj : (0, 0) ∈ grid L := by simp [grid, hL]
    exact le_trans (by simp [remainder, ht])
      (Finset.single_le_sum (f := fun j ↦ ‖sample hL j
        (remainder (symbol u v w) (dual u v w) k)‖) (fun _ _ ↦ norm_nonneg _) hj)
  have hn : 0 ≤ n := by unfold n; positivity
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hsum)
  rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  nlinarith [mul_nonneg hn (Real.sqrt_nonneg (n * (1 / 3)))]

end TriangleUniformGridTests

#print axioms TDCSG.Walls.TriangleUniform.mean
#print axioms TriangleUniformGridTests.shrinking
#print axioms TriangleUniformGridTests.undersampling

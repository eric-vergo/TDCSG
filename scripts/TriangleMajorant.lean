/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.TriangleMajorant
import TDCSG.Walls.TriangleBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact and off-root tests for a normalized 3-4-5 triangle -/

namespace TDCSG.Walls.TriangleFilter.Check

open Complex
open scoped ComplexConjugate

theorem right_angle : ∃ q : ℂ, ‖q‖ = 1 ∧ q ≠ conj q ∧ q.re = 0 := by
  obtain ⟨q, hq, hs, he⟩ := unit_root (a := 3) (b := 4) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨q, hq, hs, by linarith⟩

/-- At a mask zero, the scale bound must hold at full weight for every length. -/
theorem full_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ z w : ℂ, ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
      (n : ℝ) ^ 2 ≤ C * (‖∑ k ∈ Finset.range n, (z * I) ^ k‖ ^ 2 +
        ‖∑ k ∈ Finset.range n, (w * I) ^ k‖ ^ 2) := by
  let Y : ℂ := ⟨-3 / 5, -4 / 5⟩
  have hY : ‖Y‖ = 1 := by norm_num [Y, norm_def, normSq_apply]
  have hz : ((1 / 4 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * I + ((5 / 12 : ℝ) : ℂ) * Y = 0 := by
    apply Complex.ext <;> norm_num [Y, mul_re, mul_im]
  obtain ⟨C, hC, hc⟩ := majorant (a := 1 / 4) (b := 1 / 3) (c := 5 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro n hn
  obtain ⟨z, w, h₁, h₂, h⟩ := hc n hn
  refine ⟨z, w, h₁, h₂, ?_⟩
  simpa only [mul_one] using h I Y norm_I hY 1 zero_le_one le_rfl (by rw [hz]; simp)

/-- For the same triangle, the two undamped root sums vanish at X = Y = 1. -/
theorem undamped :
    (4 : ℝ) ^ 2 * ‖(1 / 4 : ℂ) + 1 / 3 * 1 + 5 / 12 * 1‖ ^ 2 * (1 / 16) ≤ 1 ∧
    ¬ ∃ C : ℝ, (4 : ℝ) ^ 2 * (1 / 16) ≤ C *
      (‖∑ k ∈ Finset.range 4, (I * 1) ^ k‖ ^ 2 +
        ‖∑ k ∈ Finset.range 4, (-I * 1) ^ k‖ ^ 2) := by
  constructor
  · rw [show (1 / 4 : ℂ) + 1 / 3 * 1 + 5 / 12 * 1 = 1 by ring]
    norm_num
  · have h (q : ℂ) (hq : q ^ 2 = -1) : ∑ k ∈ Finset.range 4, (q * 1) ^ k = 0 := by
      simp only [mul_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
        show q ^ 3 = -q by rw [pow_succ, hq]; ring, hq]
      ring
    rw [h I I_sq, h (-I) (by rw [neg_sq, I_sq])]
    norm_num

/-- At scales below four the mass term suffices, above four the residual suffices. -/
theorem cubic :
    (1 : ℝ) ^ 3 ≤ ((2 * 1) ^ 2 * 2 ^ 3 * (1 + 1)) * 16 * (1 / 4) ^ 2 := by
  apply balance (d := 2) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro k
  rw [one_mul]
  rcases le_total ((2 : ℝ) ^ k) 4 with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by norm_num)
  · exact le_add_of_nonneg_of_le (by positivity) (by linarith)

/-- Every scale is available even when the residual is zero. -/
theorem exact_recovery {x M C : ℝ} (hx : 0 ≤ x) (hm : x ≤ M) (hc : 0 < C)
    (h : ∀ k : ℕ, x ≤ C * (M / (2 : ℝ) ^ k)) : x = 0 := by
  have h₂ := balance (d := 1) (by decide) hx hm (ε := 0) le_rfl hc
    (fun k ↦ by simpa using h k)
  norm_num at h₂
  nlinarith

/-- Dropping the amplitude cap fails even when mass and residual are positive. -/
theorem mass_needed :
    (∀ k : ℕ, (1 : ℝ) ≤ 1 * ((1 / 32) / ((2 : ℝ) ^ k) ^ 1 + (2 : ℝ) ^ k * 1)) ∧
    ¬ ((1 : ℝ) ^ 2 ≤ ((2 * 1) ^ 1 * 2 ^ 2 * (1 + 1)) * (1 / 32) * 1 ^ 1) := by
  refine ⟨?_, by norm_num⟩
  intro k
  rw [one_mul, mul_one]
  exact le_add_of_nonneg_of_le (by positivity) (one_le_pow₀ (by norm_num))

#print axioms unit_root
#print axioms majorant
#print axioms balance
#print axioms right_angle
#print axioms full_weight
#print axioms undamped
#print axioms cubic
#print axioms exact_recovery
#print axioms mass_needed

end TDCSG.Walls.TriangleFilter.Check

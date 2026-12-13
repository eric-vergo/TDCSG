/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Basic

/-!
# Turning one vector toward another

A nearest power of the rotation leaves an angular error at most half the angle of a step.
The cosine estimate retains the dependence on the order for use at the endpoint radius two.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

private theorem exists_power_re {n : ℕ} (hn : 3 ≤ n) (u : ℂ) :
    ∃ k : ℕ, ‖u‖ * Real.cos (π / n) ≤ (exp (-(2 * π * I / n)) ^ k * u).re := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  let t := 2 * π / n
  have ht : 0 < t := by unfold t; positivity
  let a := arg u + 2 * π
  have ha : 0 < a := by unfold a; linarith [neg_pi_lt_arg u, Real.pi_pos]
  let k := ⌊a / t + 1 / 2⌋₊
  have hlo : ((k : ℝ) - 1 / 2) * t ≤ a := (le_div_iff₀ ht).mp (by
    have h : (k : ℝ) ≤ a / t + 1 / 2 := Nat.floor_le (by positivity)
    linarith)
  have hhi : a < ((k : ℝ) + 1 / 2) * t := (div_lt_iff₀ ht).mp (by
    have h : a / t + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith)
  have hθ : |a - k * t| ≤ π / n := by
    rw [show π / (n : ℝ) = t / 2 by unfold t; ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show π / (n : ℝ) ≤ π from (div_le_iff₀ hn₀).mpr (by nlinarith [Real.pi_pos])) hθ
  rw [Real.cos_abs] at hc
  have he : exp (-(2 * π * I / n)) ^ k * u =
      (‖u‖ : ℂ) * exp (((a - k * t : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul, show ((a - k * t : ℝ) : ℂ) * I =
        (k : ℂ) * -(2 * π * I / n) + arg u * I + 2 * π * I by
          unfold a t; push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one, exp_add, mul_left_comm,
      norm_mul_exp_arg_mul_I]
  refine ⟨k, ?_⟩
  rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

/-- A power turning the second vector toward the first, with the full cosine bound. -/
theorem exists_nearest_power_cos {n : ℕ} (hn : 3 ≤ n) (z w : ℂ) :
    ∃ k : ℕ, ‖z - exp (-(2 * π * I / n)) ^ k * w‖ ^ 2 ≤
      ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (‖w‖ * ‖z‖ * Real.cos (π / n)) := by
  obtain ⟨k, hk⟩ := exists_power_re hn (w * conj z)
  rw [norm_mul, norm_conj, ← mul_assoc] at hk
  refine ⟨k, ?_⟩
  rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq,
    normSq_eq_norm_sq, norm_mul, norm_pow, norm_exp_rotationAngle, one_pow, one_mul]
  linarith

/-- For orders at least three, the cosine of the residual angle is at least one half. -/
theorem exists_nearest_power {n : ℕ} (hn : 3 ≤ n) (z w : ℂ) :
    ∃ k : ℕ, ‖z - exp (-(2 * π * I / n)) ^ k * w‖ ^ 2 ≤
      ‖z‖ ^ 2 - ‖z‖ * ‖w‖ + ‖w‖ ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nearest_power_cos hn z w
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / (n : ℝ) by positivity)
    (show π / 3 ≤ π by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn))
  rw [Real.cos_pi_div_three] at hc
  refine ⟨k, hk.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ ‖w‖ * ‖z‖ by positivity)]

end TDCSG.Supercritical

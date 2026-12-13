/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Necklace
import TDCSG.CriticalRadius.SevenUpper

/-!
# The seventh necklace radius in the real cubic field
-/

public section

open scoped Real

namespace TDCSG.Supercritical

local notation "θ" => (2 * Real.cos (2 * π / 7))

/-- Squared order-seven necklace radius in terms of the real cyclotomic generator. -/
theorem necklaceRadius_seven_sq : necklaceRadius 7 ^ 2 = 4 * θ ^ 2 - 8 * θ + 8 := by
  have h : θ = 4 * Real.cos (π / 7) ^ 2 - 2 := by
    rw [show 2 * π / 7 = 2 * (π / 7) by ring, Real.cos_two_mul]
    ring
  have hi : (Real.cos (π / 7))⁻¹ ^ 2 = 4 * (θ ^ 2 - θ) := by
    have he : 1 = 4 * (θ ^ 2 - θ) * Real.cos (π / 7) ^ 2 := by
      linear_combination (θ ^ 2 - θ) * h - Seven.theta_polynomial
    rw [inv_pow, inv_eq_one_div,
      div_eq_iff (by intro hz; rw [hz, mul_zero] at he; exact one_ne_zero he)]
    exact he
  rw [necklaceRadius, Nat.cast_ofNat, Real.sq_sqrt (by positivity), hi]
  linear_combination 4 * h + 16 * Real.sin_sq_add_cos_sq (π / 7)

/-- The order-seven necklace radius allows the central certificate its full margin. -/
theorem seven_margin_lt_necklaceRadius :
    1.623576155885 + 43 / 100 < necklaceRadius 7 := by
  have h0 : 0 ≤ necklaceRadius 7 := Real.sqrt_nonneg _
  have h := Seven.Coeffs.theta_bounds
  nlinarith only [h0, necklaceRadius_seven_sq, h.1, sq_nonneg (θ - 1.246)]

/-- The order-seven necklace radius exceeds the distance between centres. -/
theorem two_lt_necklaceRadius_seven : 2 < necklaceRadius 7 := by
  linarith only [seven_margin_lt_necklaceRadius]

end TDCSG.Supercritical

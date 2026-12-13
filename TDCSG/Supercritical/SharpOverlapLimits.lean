/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.SharpOverlap
public import TDCSG.Supercritical.EqualGapLimits

/-!
# Limiting constants at the exact equal-order overlap threshold

For `U = overlapSuperRadius n n` and `F = firstRadius n n`, the limits of
`n²(U - 1)`, `n²(U - F)` and `(U - 1)/(F - 1)` are `17π²/2`, `9π²/2` and `17/8`.
-/

public section

open Filter
open scoped Real Topology

namespace TDCSG.Supercritical

/-- The excess of the overlap threshold over tangency has leading coefficient
`17π²/2` at equal orders. -/
theorem tendsto_scaled_overlapSuperRadius_equal :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (overlapSuperRadius n n - 1)) atTop
      (𝓝 (17 * π ^ 2 / 2)) := by
  apply tendsto_scaled_necklaceRadius.congr'
  filter_upwards [eventually_ge_atTop 629] with n hn
  rw [overlapSuperRadius_eq_necklaceRadius hn]

/-- The first and overlap radii are separated by a gap asymptotic to `9π²/(2n²)`. -/
theorem tendsto_scaled_overlap_first_gap :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (overlapSuperRadius n n - firstRadius n n)) atTop
      (𝓝 (9 * π ^ 2 / 2)) := by
  have h := tendsto_scaled_overlapSuperRadius_equal.sub tendsto_scaled_firstRadius_equal
  rw [show 17 * π ^ 2 / 2 - 4 * π ^ 2 = 9 * π ^ 2 / 2 by ring] at h
  apply h.congr'
  exact Eventually.of_forall fun n ↦ by dsimp; ring

/-- Relative to tangency, the ratio of the two excesses tends to `17/8`. -/
theorem tendsto_overlap_first_ratio :
    Tendsto (fun n : ℕ ↦ (overlapSuperRadius n n - 1) / (firstRadius n n - 1)) atTop
      (𝓝 (17 / 8)) := by
  have h := tendsto_scaled_overlapSuperRadius_equal.div tendsto_scaled_firstRadius_equal
    (by positivity : 4 * π ^ 2 ≠ 0)
  rw [show 17 * π ^ 2 / 2 / (4 * π ^ 2) = 17 / 8 by field_simp; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply, mul_div_mul_left _ _ (by positivity : (n : ℝ) ^ 2 ≠ 0)]

end TDCSG.Supercritical

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.TenCover
public import TDCSG.Supercritical.PolygonTrap
public import TDCSG.Supercritical.FiveExact

/-!
# Exact overlap and union thresholds at order ten

The three-polygon trap and the chord cover meet at the same radius. Its
product with the golden ratio is the fivefold union threshold.
-/

public section

open scoped Real goldenRatio

namespace TDCSG.Supercritical

private theorem ten_admissible : Admissible 10 10 :=
  admissible_of_seven_le (by decide) (by decide)

/-- The exact threshold for infinitude throughout the closed order-ten overlap. -/
theorem overlapSuperRadius_ten : overlapSuperRadius 10 10 = √(34 - 14 * √5) :=
  overlapSuperRadius_ten_le.antisymm polygonTrap_ten.2

/-- Universal infinitude holds on the entire ray, including the contact radius. -/
theorem allInfinite_overlap_ten_iff {r : ℝ} :
    AllInfinite 10 10 r (overlap r) ↔ √(34 - 14 * √5) ≤ r := by
  rw [allInfinite_overlap_iff ten_admissible, overlapSuperRadius_ten]

/-- The exact threshold for infinitude throughout the closed order-ten union. -/
theorem superRadius_ten : superRadius 10 10 = 2 := by
  rw [superRadius_eq_max_two_overlapSuperRadius ten_admissible, overlapSuperRadius_ten,
    max_eq_left]
  exact TenCover.radius_bounds.2.le.trans (by norm_num)

/-- Scaling the order-ten overlap threshold by the golden ratio gives the
order-five union threshold. -/
theorem goldenRatio_mul_overlapSuperRadius_ten :
    φ * overlapSuperRadius 10 10 = superRadius 5 5 := by
  rw [overlapSuperRadius_ten, superRadius_five]
  have hu := TenCover.sqrt_five_bounds.2
  apply (sq_eq_sq₀ (mul_nonneg Real.goldenRatio_pos.le (Real.sqrt_nonneg _))
    (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 34 - 14 * √5),
    Real.sq_sqrt (by linarith : 0 ≤ 4 - √5), Real.goldenRatio_sq, Real.goldenRatio]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

end TDCSG.Supercritical

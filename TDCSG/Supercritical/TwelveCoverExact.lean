/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.TwelveCover
public import TDCSG.Supercritical.PolygonTrap

/-!
# Exact overlap and union thresholds at order twelve

The polygon trap supplies the lower overlap bound, and the ten-triangle
cover gives universal infinitude in the overlap at the endpoint. The
union threshold is two.
-/

/-
Main statements:
* overlapSuperRadius 12 12 = √(44 - 24 * √3).
* AllInfinite 12 12 r (overlap r) ↔ √(44 - 24 * √3) ≤ r.
* superRadius 12 12 = 2.
-/

public section

open scoped Real

namespace TDCSG.Supercritical

private theorem twelve_admissible : Admissible 12 12 :=
  admissible_of_seven_le (by decide) (by decide)

/-- The exact order-twelve threshold for infinitude of every overlap orbit. -/
theorem overlapSuperRadius_twelve : overlapSuperRadius 12 12 = √(44 - 24 * √3) :=
  overlapSuperRadius_twelve_le.antisymm polygonTrap_twelve.2

/-- The full ray of universal infinitude on the order-twelve overlap includes its endpoint. -/
theorem allInfinite_overlap_twelve_iff {r : ℝ} :
    AllInfinite 12 12 r (overlap r) ↔ √(44 - 24 * √3) ≤ r := by
  rw [allInfinite_overlap_iff twelve_admissible, overlapSuperRadius_twelve]

/-- The exact order-twelve threshold for infinitude throughout the closed union. -/
theorem superRadius_twelve : superRadius 12 12 = 2 := by
  rw [superRadius_eq_max_two_overlapSuperRadius twelve_admissible, overlapSuperRadius_twelve,
    max_eq_left]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by
    have h : 1.7 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith⟩

end TDCSG.Supercritical

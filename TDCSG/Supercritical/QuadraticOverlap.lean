/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.LargeOverlap
public import TDCSG.Supercritical.QuadraticEntry
public import TDCSG.Supercritical.QuadraticLocal
import TDCSG.CriticalRadius.StrictOrbit

/-!
# A quadratic upper bound on the overlap infimum

For independent large orders the excess over tangency is bounded by a constant
divided by the square of the smaller order. The path into the central rectangle and
local infinitude both use the same squared-radius margin.
-/

public section

open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ}

/-- Between tangency and radius two, a quadratic margin gives every overlap seed
an infinite orbit, including seeds on either boundary circle. -/
theorem allInfinite_overlap_of_quadratic_margin (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hr : 1 < r) (hr' : r ≤ 2) (h : 40000 / (min m n : ℕ) ^ 2 ≤ r ^ 2 - 1) :
    AllInfinite m n r (overlap r) := by
  refine ⟨⟨0, by simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, hr.le]⟩,
    fun p hp ↦ ?_⟩
  obtain ⟨z, hz, hz₁, hz₂⟩ := orbit_meets_quadratic_box hm hn hr hr' h hp
  rw [← CriticalRadius.orbit_eq_of_mem hz]
  exact infinite_orbit_of_quadratic_margin hm hn hr hr' h hz₁ hz₂

/-- The quadratic upper bound works at every larger radius, even beyond two. -/
theorem allInfinite_overlap_of_sqrt_le (hm : 110 ≤ m) (hn : 110 ≤ n)
    (hr : √(1 + 40000 / (min m n : ℕ) ^ 2) ≤ r) : AllInfinite m n r (overlap r) := by
  obtain ⟨hr₀, h⟩ := Real.sqrt_le_iff.mp hr
  rcases le_total r 2 with hr' | hr'
  · have hk : 0 < min m n := by omega
    have hh : (0 : ℝ) < 40000 / (min m n : ℕ) ^ 2 := by positivity
    exact allInfinite_overlap_of_quadratic_margin (by omega) (by omega) (by nlinarith)
      hr' (by linarith)
  · have hp : 0 < r := by linarith
    exact ((density_iff_of_large_orders hm hn hp _ (.inr (.inr rfl))).2.mpr hr').allInfinite hp

/-- The square root gives the sharper bound on the radius itself. -/
theorem overlapSuperRadius_le_sqrt (hm : 110 ≤ m) (hn : 110 ≤ n) :
    overlapSuperRadius m n ≤ √(1 + 40000 / (min m n : ℕ) ^ 2) :=
  csInf_le bddBelow_positiveRadii ⟨by positivity, allInfinite_overlap_of_sqrt_le hm hn le_rfl⟩

/-- The excess of the overlap infimum over tangency has an inverse-square upper bound. -/
theorem overlapSuperRadius_le_quadratic (hm : 110 ≤ m) (hn : 110 ≤ n) :
    overlapSuperRadius m n ≤ 1 + 20000 / (min m n : ℕ) ^ 2 := by
  refine (overlapSuperRadius_le_sqrt hm hn).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [show (40000 : ℝ) / (min m n : ℕ) ^ 2 = 2 * (20000 / (min m n : ℕ) ^ 2) by ring]
  linarith [sq_nonneg ((20000 : ℝ) / (min m n : ℕ) ^ 2)]

end TDCSG.Supercritical

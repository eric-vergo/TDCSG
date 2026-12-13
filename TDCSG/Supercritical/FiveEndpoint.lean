/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.CoreTransfer
public import TDCSG.Supercritical.Domains
public import TDCSG.Supercritical.FiveCore
public import TDCSG.Supercritical.FiveExact

/-!
# Fivefold density at the endpoint

The triangle cover brings every core seed to the half-unit ball. Strict motion there
gives density throughout the ball, hence throughout the two disks. Together with the
necklace obstruction this settles all four properties on each of the three seed domains.
-/

public section

open Set Metric
open scoped Real goldenRatio

namespace TDCSG.Supercritical

/-- At the necklace radius itself every orbit in the closed union is dense. -/
theorem allDense_necklaceRadius_five :
    AllDense 5 5 (necklaceRadius 5) (closedUnion (necklaceRadius 5)) := by
  apply allDense_of_reaching_region (K := closedBall 0 (1 / 2)) five_admissible
    two_lt_necklaceRadius_five.le
  · intro x hx
    simpa only [mem_closedBall, dist_zero_right] using five_reach_half hx
  · intro z hz
    exact five_core_density (by simpa only [mem_closedBall, dist_zero_right] using hz)

/-- Exact fivefold thresholds on the closed union, open union and closed overlap.
The first infinite orbit occurs strictly before the three other properties, all of
which include their common endpoint. -/
theorem five_properties_iff {r : ℝ} (hr : 0 < r) (D : Set ℂ)
    (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    (HasInfinite 5 5 r D ↔ √(3 + φ) ≤ r) ∧
    (AllInfinite 5 5 r D ↔ 2 * √(4 - √5) ≤ r) ∧
    (HasDense 5 5 r D ↔ 2 * √(4 - √5) ≤ r) ∧
    (AllDense 5 5 r D ↔ 2 * √(4 - √5) ≤ r) := by
  rw [← necklaceRadius_five]
  constructor
  · have he : HasInfinite 5 5 r D ↔ HasInfinite 5 5 r (closedUnion r) := by
      rcases hD with rfl | rfl | rfl
      exacts [Iff.rfl, hasInfinite_openUnion_iff_closedUnion, hasInfinite_overlap_iff_closedUnion]
    rw [he, hasInfinite_closedUnion_iff, ← not_finite_iff_infinite,
      CriticalRadius.finite_GG_five_iff, not_lt]
  rcases le_or_gt (necklaceRadius 5) r with h | h
  · have hall := allDense_necklaceRadius_five.mono_radius five_admissible.left_le
      five_admissible.right_le five_admissible.orders two_lt_necklaceRadius_five.le h
    have hd : AllDense 5 5 r D := by
      rcases hD with rfl | rfl | rfl
      exacts [hall, (allDense_openUnion_iff_closedUnion hr).mpr hall,
        (allDense_overlap_iff_closedUnion hr).mpr hall]
    obtain ⟨p, hp⟩ := hd.1
    exact ⟨iff_of_true (hd.allInfinite hr) h, iff_of_true ⟨p, hp, hd.2 p hp⟩ h,
      iff_of_true hd h⟩
  · obtain ⟨hi, hd, ha⟩ := five_obstructions hr h D hD
    exact ⟨iff_of_false hi h.not_ge, iff_of_false hd h.not_ge, iff_of_false ha h.not_ge⟩

end TDCSG.Supercritical

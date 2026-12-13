/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FiveTriangle
public import TDCSG.Supercritical.Equality
import TDCSG.Supercritical.FiveCover
import TDCSG.CriticalRadius.SeedThreshold

/-!
# The exact fivefold supercritical radius

At the necklace contact every seed reaches the half-unit ball. The radial margin above
the critical radius is strictly larger than one half, so every orbit is already infinite.
-/

public section

open Metric Set

namespace TDCSG.Supercritical

theorem five_admissible : Admissible 5 5 := by unfold Admissible; decide

/-- The half-unit ball fits strictly inside the margin for perturbing the origin. -/
theorem five_half_margin : criticalRadius 5 + 1 / 2 < necklaceRadius 5 := by
  rw [CriticalRadius.criticalRadius_five, Real.goldenRatio, necklaceRadius_five]
  have hs : Real.sqrt 5 < 56 / 25 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 56 / 25)]
    norm_num
  have hlo : Real.sqrt (3 + (1 + Real.sqrt 5) / 2) < 43 / 20 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hhi : 53 / 40 < Real.sqrt (4 - Real.sqrt 5) := Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

theorem two_lt_necklaceRadius_five : 2 < necklaceRadius 5 := by
  rw [necklaceRadius_five]
  have h : 1 < Real.sqrt (4 - Real.sqrt 5) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  linarith

/-- From any point in the closed core the certified triangles reach the half-unit ball. -/
theorem five_reach_half {p : ℂ} (hp : p ∈ closedUnion 2) :
    ∃ z ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) p, ‖z‖ ≤ 1 / 2 := by
  obtain ⟨q, hq, hq'⟩ := exists_five_triangle_two hp
  exact reach_of_symmetrizedOrbit (by decide) two_lt_necklaceRadius_five.le hq' (five_cover hq)

/-- Every orbit in the closed union is infinite at the necklace contact itself. -/
theorem allInfinite_necklaceRadius_five :
    AllInfinite 5 5 (necklaceRadius 5) (closedUnion (necklaceRadius 5)) := by
  have hs := two_lt_necklaceRadius_five
  refine ⟨⟨leftCenter, Or.inl (mem_closedBall_self (by linarith))⟩, fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := orbit_meets_core (m := 5) (n := 5) (by decide) (by decide)
    (by decide) hp
  obtain ⟨z, hz, hnorm⟩ := five_reach_half (openUnion_subset_closedUnion 2 hq')
  rw [← CriticalRadius.orbit_eq_of_mem hq, ← CriticalRadius.orbit_eq_of_mem hz]
  have hle : criticalRadius 5 + dist 0 z ≤ necklaceRadius 5 := by
    rw [dist_zero_left]
    linarith [five_half_margin]
  exact (CriticalRadius.infinite_orbit_add_dist five_critical_coexistence.1 z).mono
    (orbit_mono 5 5 hle hle z)

theorem superRadius_five_eq_necklaceRadius : superRadius 5 5 = necklaceRadius 5 :=
  le_antisymm ((allInfinite_closedUnion_iff five_admissible).mp allInfinite_necklaceRadius_five)
    necklaceRadius_five_le_superRadius

/-- Exact common threshold for universal infinitude and the two density properties. -/
theorem superRadius_five : superRadius 5 5 = 2 * √(4 - √5) :=
  superRadius_five_eq_necklaceRadius.trans necklaceRadius_five

theorem denseRadius_five : denseRadius 5 5 = 2 * √(4 - √5) :=
  (superRadius_eq_denseRadius five_admissible).symm.trans superRadius_five

theorem minimalRadius_five : minimalRadius 5 5 = 2 * √(4 - √5) :=
  (superRadius_eq_minimalRadius five_admissible).symm.trans superRadius_five

end TDCSG.Supercritical

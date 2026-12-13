/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.SevenOrigin
public import TDCSG.Supercritical.SevenTriangle
public import TDCSG.Supercritical.SharpOverlap
public import TDCSG.Supercritical.CoreTransfer
public import TDCSG.Supercritical.Equality
import TDCSG.CriticalRadius.SeedThreshold

/-!
# Exact order-seven threshold

At order seven, the overlap and union thresholds are both the polygon contact
radius `necklaceRadius 7`. Every closed-union orbit is dense at that radius.
-/

public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Supercritical

local notation "R" => necklaceRadius 7

theorem seven_admissible : Admissible 7 7 := admissible_of_seven_le le_rfl le_rfl

/-- Every seed in the central closed ball has infinite orbit at contact. -/
theorem seven_central_infinite {p : ℂ} (hp : ‖p‖ ≤ 43 / 100) :
    (orbit 7 7 R R p).Infinite := by
  have h : 1.623576155885 + dist 0 p ≤ R := by
    rw [dist_zero_left]
    linarith [seven_margin_lt_necklaceRadius]
  exact (infinite_orbit_add_dist seven_origin.1 p).mono (orbit_mono 7 7 h h p)

/-- At contact, the entire central closed ball is approximable by strictly interior
moves from each of its points. -/
theorem seven_core_strict_density {p : ℂ} (hp : ‖p‖ ≤ 43 / 100) :
    closedBall (0 : ℂ) (43 / 100) ⊆ closure (strictOrbit 7 R p) := by
  have h : 43 / 100 < R - 1.623576155885 := by linarith [seven_margin_lt_necklaceRadius]
  exact (closedBall_subset_closedBall h.le).trans (seven_central_strict_density (hp.trans_lt h))

/-- All closed-union orbits are infinite already at the first extra polygon contact. -/
theorem allInfinite_necklaceRadius_seven : AllInfinite 7 7 R (closedUnion R) := by
  have h := two_lt_necklaceRadius_seven
  refine ⟨⟨leftCenter, Or.inl (mem_closedBall_self (by linarith))⟩, ?_⟩
  intro p hp hf
  obtain ⟨z, hz, hnorm⟩ := seven_reach hp
  rw [← orbit_eq_of_mem hz] at hf
  exact seven_central_infinite hnorm hf

theorem overlapSuperRadius_seven : overlapSuperRadius 7 7 = R :=
  le_antisymm ((allInfinite_overlap_iff seven_admissible).mp
    ((allInfinite_overlap_iff_closedUnion seven_admissible two_lt_necklaceRadius_seven.le).mpr
      allInfinite_necklaceRadius_seven)) (necklaceRadius_le_overlapSuperRadius le_rfl)

theorem superRadius_seven : superRadius 7 7 = R := by
  rw [superRadius_eq_max_two_overlapSuperRadius seven_admissible, overlapSuperRadius_seven,
    max_eq_right two_lt_necklaceRadius_seven.le]

theorem denseRadius_seven : denseRadius 7 7 = R :=
  (superRadius_eq_denseRadius seven_admissible).symm.trans superRadius_seven

theorem minimalRadius_seven : minimalRadius 7 7 = R :=
  (superRadius_eq_minimalRadius seven_admissible).symm.trans superRadius_seven

/-- The common order-seven threshold is algebraic. -/
theorem isAlgebraic_superRadius_seven : IsAlgebraic ℚ (superRadius 7 7) := by
  rw [superRadius_seven]
  exact isAlgebraic_necklaceRadius 7

theorem isAlgebraic_overlapSuperRadius_seven : IsAlgebraic ℚ (overlapSuperRadius 7 7) := by
  rw [overlapSuperRadius_seven]
  exact isAlgebraic_necklaceRadius 7

/-- At order seven the first infinite orbit appears below two, strictly before the
overlap and union thresholds. -/
theorem firstRadius_seven_lt_two : firstRadius 7 7 < 2 := by
  rw [firstRadius_eq_criticalRadius]
  exact Seven.criticalRadius_le_shiftedPair.trans_lt (by norm_num)

/-- All closed-union orbits are dense at the order-seven threshold. -/
theorem allDense_necklaceRadius_seven : AllDense 7 7 R (closedUnion R) := by
  apply allDense_of_reaching_region (K := closedBall 0 (43 / 100)) seven_admissible
    two_lt_necklaceRadius_seven.le
  · intro x hx
    have hx' : x ∈ closedUnion R :=
      union_subset_union (closedBall_subset_closedBall two_lt_necklaceRadius_seven.le)
        (closedBall_subset_closedBall two_lt_necklaceRadius_seven.le) hx
    simpa only [mem_closedBall, dist_zero_right] using seven_reach hx'
  · intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (seven_core_strict_density hz).trans
      (closure_mono (strictOrbit_subset_orbit _ _ _))

/-- At order seven, the first infinite orbit occurs at the critical radius.
Universal infinitude and the two density predicates start at the polygon contact
radius, including the endpoint, on all three seed domains. -/
theorem seven_properties_iff {r : ℝ} (hr : 0 < r) (D : Set ℂ)
    (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    (HasInfinite 7 7 r D ↔ criticalRadius 7 ≤ r) ∧
    (AllInfinite 7 7 r D ↔ R ≤ r) ∧
    (HasDense 7 7 r D ↔ R ≤ r) ∧
    (AllDense 7 7 r D ↔ R ≤ r) := by
  have hu : AllInfinite 7 7 r D ↔ R ≤ r := by
    rcases hD with rfl | rfl | rfl
    · rw [allInfinite_closedUnion_iff seven_admissible, superRadius_seven]
    · rw [allInfinite_openUnion_iff seven_admissible, superRadius_seven]
    · rw [allInfinite_overlap_iff seven_admissible, overlapSuperRadius_seven]
  have hd (h : R ≤ r) : AllDense 7 7 r D := by
    have ha := allDense_necklaceRadius_seven.mono_radius
      (by decide) (by decide) (by decide) two_lt_necklaceRadius_seven.le h
    rcases hD with rfl | rfl | rfl
    exacts [ha, (allDense_openUnion_iff_closedUnion hr).mpr ha,
      (allDense_overlap_iff_closedUnion hr).mpr ha]
  have he (h : AllDense 7 7 r D) : HasDense 7 7 r D := by
    obtain ⟨p, hp⟩ := h.1
    exact ⟨p, hp, h.2 p hp⟩
  have hb (h : HasDense 7 7 r D) : R ≤ r := by
    rw [← superRadius_seven]
    exact (allInfinite_closedUnion_iff seven_admissible).mp (h.allInfinite hr)
  refine ⟨?_, hu, ⟨hb, he ∘ hd⟩, ⟨hb ∘ he, hd⟩⟩
  rw [hasInfinite_domains_iff seven_admissible D hD, firstRadius_eq_criticalRadius]

end TDCSG.Supercritical

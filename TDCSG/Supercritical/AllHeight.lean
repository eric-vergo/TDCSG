/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Height
public import TDCSG.Supercritical.MixedHeight
public import TDCSG.Supercritical.BoxHeight
import TDCSG.Supercritical.SevenExact
public import TDCSG.Supercritical.Equality

/-! # Classification of overlap thresholds strictly below two -/

public section

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ}

/-- A uniform bound below two whenever both orders are at least seven
and at least one of them exceeds seven. -/
theorem overlapSuperRadius_le_of_seven_le (h : 7 ≤ min m n) (hne : (m, n) ≠ (7, 7)) :
    overlapSuperRadius m n ≤ 1.98 := by
  by_cases he : m = n
  · subst n
    simp only [ne_eq, Prod.mk.injEq] at hne
    exact Height.overlap_le_of_eight_le (by omega)
  by_cases hm : 20 ≤ m
  · exact overlapSuperRadius_le_of_twenty_le_left hm (by omega)
  by_cases hn : 20 ≤ n
  · exact overlapSuperRadius_le_of_twenty_le_right (by omega) hn
  exact Height.Mixed.overlap_le_of_small_ne h he (by omega)

/-- Exactly which admissible pairs have universal infinitude on the overlap
strictly below radius two. -/
theorem overlapSuperRadius_lt_two_iff (h : Admissible m n) :
    overlapSuperRadius m n < 2 ↔ 7 ≤ min m n ∧ (m, n) ≠ (7, 7) := by
  constructor
  · intro hu
    refine ⟨le_min_iff.mpr (seven_le_of_overlapSuperRadius_lt_two h hu), ?_⟩
    rintro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [overlapSuperRadius_seven] at hu
    exact hu.not_ge two_lt_necklaceRadius_seven.le
  · rintro ⟨hmn, hne⟩
    exact (overlapSuperRadius_le_of_seven_le hmn hne).trans_lt (by norm_num)

/-- The threshold for universal infinitude on the closed union is two. -/
theorem superRadius_eq_two_of_seven_le (h : 7 ≤ min m n) (hne : (m, n) ≠ (7, 7)) :
    superRadius m n = 2 := by
  have had := admissible_of_seven_le (le_min_iff.mp h).1 (le_min_iff.mp h).2
  rw [superRadius_eq_max_two_overlapSuperRadius had,
    max_eq_left ((overlapSuperRadius_lt_two_iff had).mpr ⟨h, hne⟩).le]

/-- The two density infima on the closed union are two. -/
theorem density_radii_eq_two_of_seven_le (h : 7 ≤ min m n) (hne : (m, n) ≠ (7, 7)) :
    denseRadius m n = 2 ∧ minimalRadius m n = 2 := by
  have had := admissible_of_seven_le (le_min_iff.mp h).1 (le_min_iff.mp h).2
  rw [← superRadius_eq_denseRadius had, ← superRadius_eq_minimalRadius had,
    superRadius_eq_two_of_seven_le h hne]
  exact ⟨rfl, rfl⟩

/-- Both density predicates start at two, including equality, on each
of the three seed domains for the closed action. -/
theorem density_iff_of_seven_le (h : 7 ≤ min m n) (hne : (m, n) ≠ (7, 7)) (hr : 0 < r)
    (D : Set ℂ) (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    (HasDense m n r D ↔ 2 ≤ r) ∧ (AllDense m n r D ↔ 2 ≤ r) := by
  have had := admissible_of_seven_le (le_min_iff.mp h).1 (le_min_iff.mp h).2
  obtain ⟨he, ha⟩ := density_iff_of_overlapSuperRadius_lt_two had
    ((overlapSuperRadius_lt_two_iff had).mpr ⟨h, hne⟩) hr
  rcases hD with rfl | rfl | rfl
  · exact ⟨he, ha⟩
  · exact ⟨(hasDense_openUnion_iff_closedUnion hr).trans he,
      (allDense_openUnion_iff_closedUnion hr).trans ha⟩
  · exact ⟨(hasDense_overlap_iff_closedUnion hr).trans he,
      (allDense_overlap_iff_closedUnion hr).trans ha⟩

/-- At radius two, the strict action has a dense orbit exactly at
noncentral points of the open union. All other strict orbits are singletons. -/
theorem closure_smaller_two_iff_of_seven_le (h : 7 ≤ min m n) (hne : (m, n) ≠ (7, 7))
    {p : ℂ} : closure (Annulus.smaller m n 2 p) = closedUnion 2 ↔
      p ∈ openUnion 2 ∧ p ≠ leftCenter ∧ p ≠ rightCenter := by
  have had := admissible_of_seven_le (le_min_iff.mp h).1 (le_min_iff.mp h).2
  constructor
  · intro hc
    by_contra hb
    have hs : p ∉ openUnion 2 ∨ p = leftCenter ∨ p = rightCenter := by tauto
    rw [Annulus.smaller_two_singleton hs, closure_singleton] at hc
    have hl : leftCenter ∈ closedUnion 2 := Or.inl (Metric.mem_closedBall_self (by norm_num))
    have hr : rightCenter ∈ closedUnion 2 := Or.inr (Metric.mem_closedBall_self (by norm_num))
    rw [← hc, Set.mem_singleton_iff] at hl hr
    have hd := Annulus.centres_dist
    rw [hl, hr, sub_self, norm_zero] at hd
    norm_num at hd
  · rintro ⟨hp, hl, hr⟩
    exact Annulus.closure_smaller_two had ((overlapSuperRadius_lt_two_iff had).mpr ⟨h, hne⟩)
      hp hl hr

end TDCSG.Supercritical

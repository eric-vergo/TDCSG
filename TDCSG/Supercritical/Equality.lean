/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Density
public import TDCSG.Supercritical.Thresholds

/-!
# Equality of the infinitude and density thresholds

For admissible orders, existence of one dense orbit and density of every orbit have the
same threshold as infinitude of every orbit. Infinitude holds at the common threshold.
The density conclusions below require a strict increase of radius.
-/

public section

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ}

/-- Every orbit in the closed union is dense strictly above the supercritical radius. -/
theorem allDense_of_superRadius_lt (h : Admissible m n) (hr : superRadius m n < r) :
    AllDense m n r (closedUnion r) :=
  allDense_of_allInfinite_of_lt h (two_le_superRadius h) hr (allInfinite_superRadius h)

/-- Universal density and universal infinitude have the same infimum. -/
theorem superRadius_eq_minimalRadius (h : Admissible m n) :
    superRadius m n = minimalRadius m n := by
  refine le_antisymm ((superRadius_le_denseRadius h).trans (denseRadius_le_minimalRadius h)) ?_
  by_contra! hlt
  obtain ⟨s, hs, hsm⟩ := exists_between hlt
  have hmem : s ∈ positiveRadii (AllDense m n) closedUnion :=
    ⟨by linarith [two_le_superRadius h], allDense_of_superRadius_lt h hs⟩
  exact hsm.not_ge (csInf_le bddBelow_positiveRadii hmem)

/-- Existence of a dense orbit and universal infinitude have the same infimum. -/
theorem superRadius_eq_denseRadius (h : Admissible m n) :
    superRadius m n = denseRadius m n :=
  le_antisymm (superRadius_le_denseRadius h)
    ((denseRadius_le_minimalRadius h).trans_eq (superRadius_eq_minimalRadius h).symm)

/-- The common threshold theorem for two admissible rotation orders. -/
theorem common_threshold (h : Admissible m n) :
    superRadius m n = denseRadius m n ∧ superRadius m n = minimalRadius m n ∧
      AllInfinite m n (superRadius m n) (closedUnion (superRadius m n)) ∧
      ∀ s > superRadius m n, AllDense m n s (closedUnion s) :=
  ⟨superRadius_eq_denseRadius h, superRadius_eq_minimalRadius h,
    allInfinite_superRadius h, fun _ hs ↦ allDense_of_superRadius_lt h hs⟩

/-- At order five the first infinite orbit precedes the common threshold strictly. -/
theorem five_thresholds :
    firstRadius 5 5 < superRadius 5 5 ∧
      superRadius 5 5 = denseRadius 5 5 ∧ superRadius 5 5 = minimalRadius 5 5 ∧
      AllInfinite 5 5 (superRadius 5 5) (closedUnion (superRadius 5 5)) ∧
      ∀ s > superRadius 5 5, AllDense 5 5 s (closedUnion s) :=
  ⟨firstRadius_five_lt_superRadius, common_threshold (by unfold Admissible; decide)⟩

end TDCSG.Supercritical

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import TDCSG.CriticalRadius.Five

/-!
# Walks from either starting centre

The walks of the proof start at `0` or at `e₀` (`TDCSG.Five.CenterReach`), the searches of
the running examples at `0`. If `e₀` lies in the component of `0`, both reach the same labels.

## Main statements

* `TDCSGExamples.centerReach_iff`: then `CenterReach` is reachability from `0`.
-/

public section

open TDCSG.Five (CenterReach centerGraph Label)

namespace TDCSGExamples

variable {r : ℝ} {x : ℂ}

/-- The labels reachable from `0` or `e₀` are those reachable from `0`, if `e₀` is among these. -/
theorem centerReach_iff (h : (centerGraph r x).Reachable 0 (Label.basis 0)) {w : Label} :
    CenterReach r x w ↔ (centerGraph r x).Reachable 0 w := by
  constructor
  · rintro ⟨s, rfl | rfl, hs⟩
    exacts [hs, h.trans hs]
  · exact fun hw ↦ ⟨0, .inl rfl, hw⟩

end TDCSGExamples

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CutWidth
public import TDCSG.Continuation.GermFiveExit
public import TDCSG.Continuation.AnalyticHullExact

/-!
# Supremal sample weights

A sample of one orbit carries one binary diagonal, of weight `delta`.
The empty sample contributes zero.
-/

@[expose] public section

open TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.Continuation Real

namespace TDCSG.Tensor

noncomputable section

/-- Supremum over all finite samples of a bounded orbit. -/
def orbitWeight (O : Set ℂ) : ℝ :=
  sSup {w | ∃ s : Finset ℂ, (↑s : Set ℂ) ⊆ O ∧ delta s = w}

local notation "S" => necklaceRadius 5
local notation "Q" => necklacePoint 5

/-- The strict, closed and analytically extended weights at the upper corner. -/
def FiveWeights : Prop :=
  orbitWeight (strictOrbit 5 S Q) = 5 - √5 + 4 * tan (π / 5) ∧
  orbitWeight (orbit 5 5 S S Q) = 2 + π * S ∧
  orbitWeight {y | ∃ g, Hull 5 S g Q ∧ g Q = y} = 2 + π * S

/-- For finite orbits the whole sample maximizes the weight. -/
theorem orbitWeight_finset (s : Finset ℂ) : orbitWeight (↑s : Set ℂ) = delta s := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨s, Set.Subset.rfl, rfl⟩, ?_⟩
  rintro w ⟨u, hu, rfl⟩
  exact delta_mono hu

end

end TDCSG.Tensor

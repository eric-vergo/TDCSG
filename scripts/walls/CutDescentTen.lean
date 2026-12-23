/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.CutDescentTen

open TDCSG TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Supercritical
open TDCSG.Walls.FiniteCut
open scoped Real

#print axioms Axial.strict_orbit
#print axioms axial_ten
#print axioms fifty_two_le_of_certified_ten

namespace TDCSG.Checks.CutDescentTen

local notation "U" => overlapSuperRadius 10 10
local notation "x₀" => ((√5 : ℝ) : ℂ) - 2
local notation "y₀" => Five.Cyc.embed ⟨13, 2, 6, 10⟩

/-- Check the explicit endpoint and word and both orientations of the budget. -/
theorem axial_test :
    (disks 10).endpoint x₀ y₀ = ENNReal.ofReal U ∧
      (∃ w, w.length = 10 ∧ (disks 10).run w x₀ = y₀ ∧ (disks 10).price w x₀ = U) ∧
      Within 10 U x₀ y₀ 52 ∧ ¬ Within 10 U x₀ y₀ 51 ∧ ¬ Fence 10 U y₀ x₀ := by
  obtain ⟨he, hl, hw, hp, hn, hb⟩ := axial_ten
  exact ⟨he, ⟨_, hl, hw, hp⟩, (hb 52).mpr le_rfl, mt (hb 51).mp (by decide), hn⟩

/-- Fifty-one sites fail at equality even though ten suffice just above. -/
theorem budget_jump :
    ¬ Certified 10 U 51 ∧ ∀ r : ℝ, U < r → r < 2 → Certified 10 r 10 := by
  refine ⟨mt fifty_two_le_of_certified_ten (by decide), fun r hr hr' ↦ ?_⟩
  simpa [hr'] using certified_ten hr

#print axioms axial_test
#print axioms budget_jump

end TDCSG.Checks.CutDescentTen

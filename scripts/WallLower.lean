/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks for the fivefold barrier lower bounds -/

open Set Metric MeasureTheory TDCSG TDCSG.CriticalRadius TDCSG.ThinWall
open scoped ENNReal

namespace WallLowerChecks

local notation "R" => criticalRadius 5

private theorem zero_infinite {r : ℝ} (hr : R ≤ r) : (orbit 5 5 r r 0).Infinite :=
  Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hr hr 0)

/-- The linear lower bound has a positive numerator at radius one above criticality. -/
theorem one_above_length (D : Set ℂ) (hc : IsClosed D)
    (hf : ∀ a ∈ orbit 5 5 (R + 1) (R + 1) 0, (component 5 (R + 1) D a).Finite) :
    2 ≤ (chordPrefixes.card : ℝ≥0∞) * μH[1] D := by
  have h := linear_length_bound (lt_add_one R) (zero_infinite (lt_add_one R).le) hc hf
  simpa using h

/-- Deleting the origin still leaves an infinite component of its orbit. -/
theorem singleton_leaves_infinite_component :
    ∃ a ∈ orbit 5 5 (R + 1) (R + 1) 0, (component 5 (R + 1) {0} a).Infinite := by
  by_contra! h
  have hm := one_above_length {0} isClosed_singleton h
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ one_pos
  simp at hm

/-- The large-radius statement applies to an actual infinite orbit at every radius in range. -/
theorem zero_quadratic_length :
    ∃ c > (0 : ℝ), ∃ R₀ > R, ∀ r ≥ R₀,
      (orbit 5 5 r r 0).Infinite ∧ ∀ D : Set ℂ, IsClosed D →
        (∀ a ∈ orbit 5 5 r r 0, (component 5 r D a).Finite) →
        ENNReal.ofReal (c * r ^ 2) ≤ μH[1] (D ∩ closedBall 0 (r + 1)) := by
  obtain ⟨c, hc, R₀, hR₀, h⟩ := quadratic_length_bound
  refine ⟨c, hc, R₀, hR₀, fun r hr ↦ ⟨?_, ?_⟩⟩
  · exact zero_infinite (hR₀.le.trans hr)
  · exact h r hr 0 (zero_infinite (hR₀.le.trans hr))

end WallLowerChecks

#print axioms TDCSG.ThinWall.closedBall_subset_badShifts
#print axioms TDCSG.ThinWall.diameter_le_sum_prefix_lengths
#print axioms TDCSG.ThinWall.linear_length_bound
#print axioms TDCSG.ThinWall.packing_length_bound
#print axioms TDCSG.ThinWall.quadratic_length_bound
#print axioms WallLowerChecks.one_above_length
#print axioms WallLowerChecks.singleton_leaves_infinite_component
#print axioms WallLowerChecks.zero_quadratic_length

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenStep

/-!
# The limiting switch gauge

The limiting inequality for inclusion at the k-th Fibonacci threshold is
labelGauge a ≤ 2 * (2 + (φ − 1)).
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.Five.Label

/-- The limit of the sum of absolute coordinates after division by the k-th Fibonacci number. -/
noncomputable def labelGauge (a : Label) : ℝ :=
  ∑ j, |(φ - 1) * (a j : ℝ) - (goldenStep a j : ℝ)|

/-- The limiting pattern in the plane, after dividing the centre displacement by 2(φ − 1)^k. -/
def switchLimit : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧ labelGauge a ≤ 2 * (2 + (φ - 1))}

/-- The limiting pattern when the pair budget is ⌊3 F_{k+2}/2⌋. -/
def thirdSwitchLimit : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧ labelGauge a ≤ 3 * (2 + (φ - 1))}

/-- The limiting pattern when the pair budget is ⌊p F_{k+2}/q⌋, for positive q. -/
def rationalSwitchLimit (p q : ℕ) : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧ (q : ℝ) * labelGauge a ≤ 2 * p * (2 + (φ - 1))}

end TDCSG.Five.Label

end

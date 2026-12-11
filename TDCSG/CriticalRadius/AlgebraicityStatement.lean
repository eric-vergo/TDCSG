/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TDCSG.CriticalRadius.Basic

/-!
# Algebraicity of the critical radius

The critical radius is conjectured to be algebraic over the rationals for every rotation order.
If no radius gives an infinite group, the critical radius is zero by convention.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

/-- The conjecture that the critical radius is algebraic for every rotation order. -/
def Algebraicity : Prop :=
  ∀ n : ℕ, IsAlgebraic ℚ (criticalRadius n)

/-- The conjecture restricted to orders admitting a radius with an infinite group. -/
def AlgebraicityOfNonempty : Prop :=
  ∀ n : ℕ, (infiniteRadii n).Nonempty → IsAlgebraic ℚ (criticalRadius n)

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalInwardPersistence

/-!
# Persistence under uniform erosion

Unit endpoint speeds are a special case of strictly inward endpoint velocities.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

variable {ι κ : Type*} (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ}

/-- An infinite component persists at a positive inward motion of the windows when the shifts
are algebraic and the endpoint velocities are induced by a single rational linear map. -/
theorem exists_pos_infinite_component [Finite ι] [Finite κ] (hD : G.Velocity D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite) :
    ∃ t > 0, ∃ v, (G.comp (G.edges t) v).Infinite :=
  G.exists_pos_infinite_component_of_inward hD.inward ha hinf

end TDCSG.CriticalRadius.IntervalSystem

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PenroseWindow

/-!
# Real coordinates in the two projection planes
-/

@[expose] public section

namespace TDCSG.Five.Label

/-- The physical projection extended to real coordinates. -/
noncomputable def realProj (t : Fin 5 → ℝ) : ℂ := ∑ j, (t j : ℂ) * dir j

/-- The internal projection extended to real coordinates. -/
noncomputable def realInternal (t : Fin 5 → ℝ) : ℂ := ∑ j, (t j : ℂ) * dir j ^ 2

end TDCSG.Five.Label

end

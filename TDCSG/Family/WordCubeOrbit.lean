/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCubeOrbit

/-!
# Infinite orbits from translation words on three faces
-/

@[expose] public section

namespace TDCSG.Family

/-- A word cube certifies an infinite orbit at its own radius. -/
theorem WordCube.infinite_orbit {n : ℕ} {r : ℝ} {p v w d : ℂ} {A B D : List Letter}
    (h : WordCube n r p v w d A B D) : (orbit n n r r p).Infinite :=
  h.toSplitCube.infinite_orbit

end TDCSG.Family

end

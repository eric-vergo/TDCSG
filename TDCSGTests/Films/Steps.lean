/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film

/-!
# The check of the steps of a film

Each film must pass the checks of PILean's scene engine, end every step with a named pause point that
has a caption, and rest long enough for the caption to be read (`stepErrors`). The test module of each
part of the films uses it.
-/

namespace TDCSGTests.Films

open PILean PILean.Exact PILean.Picture PILean.Scene TDCSGFigures TDCSGFigures.Films

/-- What is wrong with the steps of a film. -/
def stepErrors {K : Type} [Scalar K] [DecidableEq K] (s : Scene K) : List String :=
  let ps := s.pauses
  let starts := 0 :: ps.map (·.2.1)
  s.check.map (fun p => toString (repr p)) ++
    (if ps.isEmpty then ["no step"] else []) ++
    (if s.poster.isNone then ["no still"] else []) ++
    (if (ps.getLast?.map (·.2.1)) == some s.dur then []
      else ["the film goes on after its last step"]) ++
    (ps.zip starts).filterMap fun ((n, t, caption), t₀) =>
      if caption.isEmpty then some s!"{n}: no caption"
      else if t - t₀ < readTime caption then some s!"{n}: too short for its caption"
      else none

/-- The films of the list whose steps have something wrong, each with what it is. -/
def filmErrors (fs : List Film) : List (String × List String) :=
  (fs.map fun f => (f.name, stepErrors f.scene)).filter (!·.2.isEmpty)

end TDCSGTests.Films

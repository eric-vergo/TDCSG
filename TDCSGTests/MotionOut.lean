/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5, OpenAI GPT-6.3 Astra
-/
import TDCSGTests.FilmsOut
import TDCSGTests.Motions.Export

/-!
# Browser file export for the animations and the films of the site

`tdcsg-motion-out DIR` writes the animations to `DIR` and the films to `DIR/films`.
-/

open TDCSGTests.Motions

/-- Write all animations and films, or report a failed export. -/
def main (args : List String) : IO UInt32 := do
  let [dir] := args | do
    IO.eprintln "usage: tdcsg-motion-out DIR"
    return 2
  try
    let errors ← exportMotions dir siteMotions
    for e in errors do IO.eprintln e
    unless errors.isEmpty do
      IO.eprintln "animation checks failed; motion files were not installed"
      return 1
    TDCSGTests.FilmsOut.writeFilms (System.FilePath.mk dir / "films")
    IO.println s!"motion files written to {dir}"
    return 0
  catch e =>
    IO.eprintln s!"motion export failed: {e}"
    return 1

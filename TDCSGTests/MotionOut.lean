/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5, OpenAI GPT-6.3 Astra
-/
import TDCSGTests.Motions.Export

/-! # Browser file export for the animations of the site -/

open TDCSGTests.Motions

/-- The files of the renditions that the strict check refuses (`archivedRenditions`). -/
def archive : System.FilePath := "blueprint/animations/standalone"

/-- Write all animations, the recorded refusals from `archive`, or report a failed export. -/
def main (args : List String) : IO UInt32 := do
  let [dir] := args | do
    IO.eprintln "usage: tdcsg-motion-out DIR"
    return 2
  try
    let errors ← exportMotions dir siteMotions (archive := some archive)
    for e in errors do IO.eprintln e
    unless errors.isEmpty do
      IO.eprintln "animation checks failed; motion files were not installed"
      return 1
    IO.println s!"motion files written to {dir}"
    return 0
  catch e =>
    IO.eprintln s!"motion export failed: {e}"
    return 1

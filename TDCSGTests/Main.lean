/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import TDCSGCompute.SelfTest
import TDCSGTests.FigureData
import TDCSGTests.FilmData
import TDCSGTests.Films
import TDCSGTests.FrameWords
import TDCSGTests.FramePair
import TDCSGTests.Motions
import TDCSGTests.Motions.ExportTests
import TDCSGTests.PinnedRevision

/-!
# The test driver

`lake test` builds this executable, and with it the tests of `TDCSGTests.FigureData`,
`TDCSGTests.FilmData`, `TDCSGTests.Films`, `TDCSGTests.FrameWords`, `TDCSGTests.FramePair`,
`TDCSGTests.Motions` and `TDCSGTests.PinnedRevision` (`#guard` lines, evaluated when the modules are
built), and runs the motion export checks and the orbit engine tests (`TDCSGCompute.runSelfTests`).
It checks each animation with PILean's engine (`TDCSGTests.Motions.engineErrors`) and requires at
least `TDCSGTests.Motions.labelGap` pixels between labels (`TDCSGTests.Motions.labelGapErrors`).
-/

/-- Run the exporter and orbit tests. Require every animation to pass the engine and spacing
checks. -/
def main : IO UInt32 := do
  TDCSGTests.Motions.ExportTests.run
  let code ← TDCSGCompute.runSelfTests
  let errors := TDCSGTests.Motions.engineErrors
  for e in errors do IO.eprintln e
  IO.println s!"animations: {(TDCSGTests.Motions.siteMotions ++ TDCSGTests.Motions.otherMotions).size} checked by PILean's engine, \
    {errors.length} errors"
  let gaps := TDCSGTests.Motions.labelGapErrors
  for e in gaps do IO.eprintln e
  IO.println s!"labels of the animations: {gaps.length} closer than \
    {TDCSGTests.Motions.labelGap} px"
  return if errors.isEmpty && gaps.isEmpty then code else 1

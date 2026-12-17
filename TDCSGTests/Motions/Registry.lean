/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5, OpenAI GPT-6.3 Astra
-/
import TDCSGFigures

/-! # Site animations and diagnostics for each rendition -/

namespace TDCSGTests.Motions

open PILean PILean.Exact TDCSGFigures TDCSGFigures.Early

/-- The animations of the site, with the names of their files in the site: the declaration's name,
without the name of its module where the module's name begins it (`walkToLeaf`, declared in
`TDCSGFigures.Confinement`). -/
def siteMotions : Array (String × PILean.Plane.MotionPanels) := #[
  ("TDCSGFigures.wordLoop1", wordLoop1),
  ("TDCSGFigures.wordLoop2", wordLoop2),
  ("TDCSGFigures.wordLoop3", wordLoop3),
  ("TDCSGFigures.Lift.framePair", Lift.framePair),
  ("TDCSGFigures.extensionJump", extensionJump),
  ("TDCSGFigures.disjointDisks", disjointDisks),
  ("TDCSGFigures.generatorStep", generatorStep),
  ("TDCSGFigures.wordSteps", wordSteps),
  ("TDCSGFigures.exchangedIntervals", exchangedIntervals),
  ("TDCSGFigures.chordOrbit", chordOrbit),
  ("walkToLeaf", Confinement.walkToLeaf),
  ("TDCSGFigures.orbitRadius", orbitRadius),
  ("lensRadius", Lens.lensRadius),
  ("terminalCrossing", Levels.terminalCrossing),
  ("componentOfZero", Confinement.componentOfZero),
  ("levelWinding", Levels.levelWinding)]

/-- The least room, in pixels, between two labels of an animation in any key, wide
or narrow: two names closer than this can read as one (`−13` beside `8` reads as `−138`). -/
def labelGap : Float := 3

/-- Wide and optional narrow pictures, each paired with its file stem. -/
def renditions (name : String) (P : Plane.MotionPanels) : Array (String × Plane.MotionPanels) :=
  match P.narrow with
  | none => #[(name, P)]
  | some n => #[(name, P), (name ++ "-narrow", n)]

/-- The narrow renditions that PILean's strict layout check refuses, each with the number of its
diagnostics: labels of the legend, or one level label, lie over lines. The site serves the archived
files of these renditions, as of all its animations. Any other refusal, or another number of
diagnostics, fails the checks. -/
def archivedRenditions : List (String × Nat) := [
  ("TDCSGFigures.wordLoop1-narrow", 12),
  ("TDCSGFigures.wordLoop2-narrow", 12),
  ("TDCSGFigures.wordLoop3-narrow", 14),
  ("terminalCrossing-narrow", 1)]

/-- True if `errors` are the recorded refusal of the rendition `file`. -/
def recordedRefusal (file : String) (errors : List String) : Bool :=
  archivedRenditions.lookup file == some errors.length &&
    errors.all fun e => e.contains "label “" && e.contains " lies over “"

/-- All engine errors and, independently, all pairs of labels closer than `labelGap` pixels.
Both checks use the same rendered keys. -/
def diagnostics (file : String) (r : Plane.MotionPanelsReport) : List String × List String :=
  let engine := r.errors.toList.map fun e => s!"{file}: {e}"
  let gaps := r.panels.toList.zipIdx.flatMap fun (pr, i) =>
    pr.keys.figs.toList.zipIdx.flatMap fun (f, k) =>
      (f.problems { labelTolerance := -labelGap }).toList.filterMap fun p =>
        if p.kind == .labelOverlap then
          some s!"{file}: panel {i + 1}, key {k}: {p.message}, closer than {labelGap} px"
        else none
  (engine, gaps)

end TDCSGTests.Motions

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5, OpenAI GPT-6.3 Astra
-/
import TDCSGTests.Motions.Checks

/-!
# Diagnostics for the animation test driver

Only the test driver needs the two complete lists. The browser exporter checks each report
as it writes the corresponding files.
-/

namespace TDCSGTests.Motions

/-- Keep only messages after checking each rendition. The refusals recorded in `archivedRenditions`
are left out, and a recorded rendition that passes or fails otherwise is an engine error. -/
private def messages : List String × List String := Id.run do
  let mut engine := #[]
  let mut gaps := #[]
  for (name, P) in siteMotions do
    for (file, Q) in renditions name P do
      let (es, gs) := diagnostics file Q.report
      if recordedRefusal file (es ++ gs) then continue
      if (archivedRenditions.lookup file).isSome then
        engine := engine.push s!"{file}: not the recorded refusal"
      engine := engine ++ es.toArray
      gaps := gaps ++ gs.toArray
  return (engine.toList, gaps.toList)

/-- The errors PILean's engine reports for the animations of the site and their narrow renditions,
each with the animation's name: every move drawn must land on its next key, every rest show its
still, the writer agree with the baker. The refusals of `archivedRenditions` are not among them.
The test driver runs this compiled and fails when it is not
empty. -/
def engineErrors : List String :=
  messages.1

/-- The labels of the keys of every animation of the site (`siteMotions`), wide and narrow, that
come closer to another label than `labelGap`, each with the animation's name, rendition, panel and
key: PILean's layout check with its label tolerance set to `-labelGap`, so that two labels' boxes
must stand that far apart. The test driver runs this compiled and fails when it is not empty. -/
def labelGapErrors : List String :=
  messages.2

end TDCSGTests.Motions

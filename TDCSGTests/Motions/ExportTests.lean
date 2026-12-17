/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSGTests.Motions.Export

/-!
# Motion export failures

`lake test` runs the exporter against small pictures in temporary directories.
-/

namespace TDCSGTests.Motions.ExportTests

open PILean PILean.Plane PILeanTest.MotionPanelsChecks TDCSGTests.Motions

/-- One small panel with a moving point. -/
private def picture : MotionPanels :=
  { turnSlide with panels := turnSlide.panels.extract 1 2, width := 96 }

/-- An incorrectly declared slide under a policy that still lets the SVG writer run. -/
private def wrong : MotionPanels :=
  { picture with checks := .warn, panels := picture.panels.modify 0 fun p =>
    { p with motion := { p.motion with steps := p.motion.steps.modify 0 fun _ =>
      { moves := #[("X", .slide ⟨2, 0⟩)] } } } }

/-- Two stationary labels separated by a small horizontal gap. -/
private def labelled (x : Float) : MotionPanels :=
  { picture with width := 240, panels := picture.panels.map fun p =>
    { p with motion := { p.motion with keys := p.motion.keys.map fun f =>
      { f with items := f.items ++
        #[Plane.label "Y" ⟨0, -1⟩ .center, Plane.label "Z" ⟨x, -1⟩ .center] } } } }

/-- Reject an incomplete set even if all the other files are present. -/
private def expectFailure (action : IO Unit) : IO Unit := do
  try action catch _ => return
  throw <| IO.userError "expected export failure"

/-- A final symbolic link stays forbidden through trailing separators and dots. -/
private def links : IO Unit := IO.FS.withTempDir fun root => do
  let target := root / "target"
  let alias := root / "alias"
  IO.FS.createDir target
  let result ← IO.Process.output {
    cmd := "/bin/ln", args := #["-s", target.toString, alias.toString] }
  unless result.exitCode == 0 do throw <| IO.userError result.stderr
  for ending in ["", "/", "/.", "//././"] do
    let dir := System.FilePath.mk (alias.toString ++ ending)
    expectFailure (discard <| exportMotions dir #[("valid", picture)])
  unless (← target.readDir).isEmpty do throw <| IO.userError "wrote through a destination link"

/-- Inject failures during saving, replacement and recovery. After a second failure, the other
original still has to return to the destination and the message must locate the backup. -/
private def rollback (faults : List Nat) : IO Unit := IO.FS.withTempDir fun root => do
  let dir := root / "out"
  IO.FS.createDir dir
  for name in ["valid.svg", "valid.json", "other"] do IO.FS.writeFile (dir / name) name
  let count ← IO.mkRef 0
  let move := fun src dst => do
    let i ← count.get
    count.set (i + 1)
    if faults.contains i then throw <| IO.userError s!"move failed at {i}"
    IO.FS.rename src dst
  let mut message := ""
  try
    discard <| exportMotionsWith move dir #[("valid", picture)]
  catch e => message := e.toString
  for i in faults do
    unless message.contains s!"move failed at {i}" do
      throw <| IO.userError s!"lost error: {message}"
  let files ← dir.readDir
  for entry in files do
    unless (← IO.FS.readFile entry.path) == entry.fileName do
      throw <| IO.userError "unexpected replacement after failure"
  if faults.length == 1 then
    unless files.size == 3 && (← root.readDir).size == 1 do
      throw <| IO.userError "incomplete rollback"
  else
    let some backup := (← root.readDir).find? (·.fileName.startsWith ".motion-backup-")
      | throw <| IO.userError "missing backup"
    let #[saved] := ← backup.path.readDir | throw <| IO.userError "expected one unrestored file"
    unless files.size == 2 && (← IO.FS.readFile saved.path) == saved.fileName &&
        message.contains saved.path.toString && message.contains dir.toString do
      throw <| IO.userError s!"incomplete recovery details: {message}"

/-- Check refusal of a broken rendition, a broken file and a late failure in a group. -/
private def render : IO Unit := IO.FS.withTempDir fun root => do
  let mut found := false
  for i in [1:41] do
    let spaced := labelled (i.toFloat / 50)
    let (es, gs) := diagnostics "labels" spaced.report
    if es.isEmpty && !gs.isEmpty then
      let errors ← exportMotions (root / "labels") #[("labels", spaced)]
      unless errors.toList == gs && !(← (root / "labels").pathExists) do
        throw <| IO.userError "a spacing error alone must stop the export"
      found := true
      break
  unless found do throw <| IO.userError "missing spacing fixture"
  let dir := root / "out"
  let good := #[("valid", picture)]
  let errors ← exportMotions dir good
  unless errors.isEmpty do throw <| IO.userError s!"{errors}"
  checkFiles dir good
  let poster := dir / "valid-poster.png"
  IO.FS.writeFile poster ""
  expectFailure (checkFiles dir good)
  IO.FS.removeFile poster
  expectFailure (checkFiles dir good)
  IO.FS.writeFile poster "prior"
  let bad := good.push ("broken", wrong)
  let faults ← exportMotions dir bad
  unless faults.any (·.contains "broken: panel Slide: step 1") do
    throw <| IO.userError s!"missing slide diagnostics: {faults}"
  unless (← IO.FS.readFile poster) == "prior" && (← dir.readDir).size == 7 do
    throw <| IO.userError "failed export changed the destination"
  let narrow := { picture with narrowWidth := some 12 }
  let errors ← exportMotions (root / "missing" / ".") #[("small", narrow)]
  unless !errors.isEmpty && errors.all (·.startsWith "small-narrow:") &&
      !(← (root / "missing").pathExists) do
    throw <| IO.userError s!"expected only narrow errors: {errors}"
  IO.FS.writeFile (dir / "unrelated") "keep"
  unless (← exportMotions dir good).isEmpty && (← IO.FS.readFile (dir / "unrelated")) == "keep" &&
      (← poster.metadata).byteSize > 5 && (← root.readDir).size == 1 do
    throw <| IO.userError "failed to refresh a complete export"

/-- Only the recorded number of label diagnostics of a recorded rendition is accepted, and an
archive does not excuse a rendition that is not recorded. -/
private def refusals : IO Unit := IO.FS.withTempDir fun root => do
  let label := "terminalCrossing-narrow: label “x” (element 1) lies over “y” (element 0)"
  unless recordedRefusal "terminalCrossing-narrow" [label] &&
      !recordedRefusal "terminalCrossing-narrow" [] &&
      !recordedRefusal "terminalCrossing-narrow" [label, label] &&
      !recordedRefusal "terminalCrossing-narrow" ["terminalCrossing-narrow: step 1"] &&
      !recordedRefusal "terminalCrossing" [label] do
    throw <| IO.userError "wrong recorded refusal"
  let errors ← exportMotions (root / "out") #[("broken", wrong)] (archive := some root)
  if errors.isEmpty then throw <| IO.userError "the archive excused an unrecorded refusal"
  let errors ← exportMotions (root / "out") #[("terminalCrossing-narrow", picture)]
    (archive := some root)
  unless errors.any (·.contains "not the recorded refusal") && !(← (root / "out").pathExists) do
    throw <| IO.userError "a recorded rendition that passes must be reported"

/-- Run the exporter checks under the native test driver. -/
def run : IO Unit := do
  refusals
  links
  for faults in [[1], [4], [4, 5]] do rollback faults
  render

end TDCSGTests.Motions.ExportTests

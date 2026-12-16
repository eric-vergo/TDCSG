/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSGTests.MotionOut

/-!
# Motion export failures

Run `lake env lean TDCSGTests/MotionExport.lean` after building `tdcsg-motion-out`.
-/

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

#eval IO.FS.withTempDir fun root => do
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
  let errors ← exportMotions (root / "missing") #[("small", narrow)]
  unless !errors.isEmpty && errors.all (·.startsWith "small-narrow:") &&
      !(← (root / "missing").pathExists) do
    throw <| IO.userError s!"expected only narrow errors: {errors}"
  IO.FS.writeFile (dir / "unrelated") "keep"
  unless (← exportMotions dir good).isEmpty && (← IO.FS.readFile (dir / "unrelated")) == "keep" &&
      (← poster.metadata).byteSize > 5 && (← root.readDir).size == 1 do
    throw <| IO.userError "failed to refresh a complete export"

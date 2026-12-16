/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5, OpenAI GPT-6.3 Astra
-/
import TDCSGFigures
import PILeanTest.MotionPanels
import TDCSGTests.Motions.Checks

/-!
# What the browser checks of the animations expect

`tdcsg-motion-out DIR` writes, for each animation of the site and for its narrow rendition, the
files that PILean's browser checks read, named by the declaration (`TDCSGFigures.wordLoop1`, with
`-narrow` for the narrow rendition, when the animation has one): the animated SVG, the still of each
key (`-key<k>.svg`), the poster key's PNG (`-poster.png`), and the expectations (`.json`), written
by PILean's own writer `PILeanTest.MotionPanelsChecks.expectations` from the motion's report: at
every rest each actor's anchor in the key's still, every turn with its centre, start, angle and the
eased fraction done at a quarter, a half and three quarters of it, each panel's box, and every
actor's position at every rest and at three points of every move, so that a check can tell that the
panels are in phase.

`scripts/check-motion.py` reads the folder: PILean's `tools/motion-browser-check.py` checks the
standalone files, and PILean's `motion_browser.py` checks the moving pictures of the built site
against the same expectations.
-/

open PILean PILean.Plane TDCSGFigures

open TDCSGTests.Motions

/-- Check and write one rendition. The report stays local to this call. -/
private def writeRendition (dir : System.FilePath) (file : String) (Q : MotionPanels) :
    IO (Array String) := do
  let r := Q.report
  let (engine, gaps) := diagnostics file r
  let errors := (engine ++ gaps).toArray
  let .ok svg := r.svg? | do
    if errors.isEmpty then return #[s!"{file}: SVG refused"]
    return errors
  unless errors.isEmpty do return errors
  let some png := r.keyStillPng Q.poster | return #[s!"{file}: missing poster PNG"]
  if png.isEmpty then return #[s!"{file}: empty poster PNG"]
  IO.FS.writeFile (dir / s!"{file}.svg") svg
  for k in [0:Q.keyCount] do
    IO.FS.writeFile (dir / s!"{file}-key{k}.svg") (r.keyStillSvg k)
  IO.FS.writeBinFile (dir / s!"{file}-poster.png") png
  IO.FS.writeFile (dir / s!"{file}.json") (PILeanTest.MotionPanelsChecks.expectations file r)
  return #[]

/-- Write the valid renditions of `P` into `dir`. Return engine, spacing and poster errors. -/
def writePanels (dir : System.FilePath) (name : String) (P : MotionPanels) :
    IO (Array String) := do
  let mut errors := #[]
  for (file, Q) in renditions name P do
    errors := errors ++ (← writeRendition dir file Q)
  return errors

namespace TDCSGTests.Motions

/-- Require a complete flat export before moving any files into place. -/
def checkFiles (dir : System.FilePath) (motions : Array (String × MotionPanels)) : IO Unit := do
  let mut files := #[]
  for (name, P) in motions do
    for (file, Q) in renditions name P do
      files := files ++ #[s!"{file}.svg", s!"{file}.json", s!"{file}-poster.png"]
      for k in [0:Q.keyCount] do
        files := files.push s!"{file}-key{k}.svg"
  for file in files do
    let info ← (dir / file).symlinkMetadata
    unless info.type == .file && info.byteSize > 0 do
      throw <| IO.userError s!"incomplete motion file: {file}"
  unless (← dir.readDir).size == files.size do
    throw <| IO.userError "unexpected or duplicate motion files"

/-- Reject collisions with links and special files before replacing any ordinary files. -/
private def existing (path : System.FilePath) : IO Bool := do
  try
    unless (← path.symlinkMetadata).type == .file do
      throw <| IO.userError s!"cannot replace {path}"
    return true
  catch
    | .noFileOrDirectory .. => return false
    | e => throw e

/-- Install a complete directory, or update only the matching files of an existing folder.
Keep the originals in a separate folder until all replacements succeed. -/
private def install (stage dir backup : System.FilePath) : IO Unit := do
  try
    unless (← dir.symlinkMetadata).type == .dir do
      throw <| IO.userError s!"expected an output directory: {dir}"
  catch
    | .noFileOrDirectory .. =>
      IO.FS.rename stage dir
      return
    | e => throw e
  let files ← stage.readDir
  let prior ← files.filterM fun entry => existing (dir / entry.fileName)
  IO.FS.createDir backup
  let saved ← IO.mkRef #[]
  let installed ← IO.mkRef #[]
  try
    for entry in prior do
      IO.FS.rename (dir / entry.fileName) (backup / entry.fileName)
      saved.modify (·.push entry.fileName)
    for entry in files do
      IO.FS.rename entry.path (dir / entry.fileName)
      installed.modify (·.push entry.fileName)
  catch e =>
    for file in ← installed.get do IO.FS.removeFile (dir / file)
    for file in ← saved.get do IO.FS.rename (backup / file) (dir / file)
    IO.FS.removeDir backup
    throw e
  IO.FS.removeDirAll backup

/-- Export registered pictures with distinct file stems. Check every rendition before installing
the set. On a motion error, discard the staging files and return all messages. -/
def exportMotions (dir : System.FilePath) (motions : Array (String × MotionPanels)) :
    IO (Array String) := do
  for (name, _) in motions do
    unless !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c ∈ ['.', '_', '-']) do
      throw <| IO.userError "expected a flat motion file stem"
  let parent := dir.parent.getD "."
  IO.FS.createDirAll parent
  let nonce ← IO.rand 0 (2 ^ 64 - 1)
  let stage := parent / s!".motion-{nonce}"
  IO.FS.createDir stage
  try
    let mut errors := #[]
    for (name, P) in motions do
      let es ← writePanels stage name P
      errors := errors ++ es
      IO.println s!"{name}: {P.keyCount} keys, {es.size} errors"
    if errors.isEmpty then
      checkFiles stage motions
      install stage dir (parent / s!".motion-backup-{nonce}")
    return errors
  finally
    if ← stage.pathExists then IO.FS.removeDirAll stage

end TDCSGTests.Motions

/-- Write all animations or report a failed export. -/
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
    IO.println s!"motion files written to {dir}"
    return 0
  catch e =>
    IO.eprintln s!"motion export failed: {e}"
    return 1

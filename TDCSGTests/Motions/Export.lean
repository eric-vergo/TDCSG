/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5, OpenAI GPT-6.3 Astra
-/
import TDCSGFigures
import PILeanTest.MotionPanels
import TDCSGTests.Motions.Registry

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

/-- The names of the files of the rendition `file` with `keys` keys. -/
private def renditionFiles (file : String) (keys : Nat) : Array String :=
  #[s!"{file}.svg", s!"{file}.json", s!"{file}-poster.png"] ++
    (Array.range keys).map fun k => s!"{file}-key{k}.svg"

/-- Check and write one rendition. The report stays local to this call. With an `archive`, the
files of a rendition that is refused as recorded (`recordedRefusal`) are copied from there; a
recorded rendition that passes, or fails otherwise, is an error. -/
private def writeRendition (archive : Option System.FilePath) (dir : System.FilePath)
    (file : String) (Q : MotionPanels) : IO (Array String) := do
  let r := Q.report
  let (engine, gaps) := diagnostics file r
  let errors := (engine ++ gaps).toArray
  if let some source := archive then
    if (archivedRenditions.lookup file).isSome then
      unless recordedRefusal file errors.toList do
        return errors.push s!"{file}: not the recorded refusal"
      for f in renditionFiles file Q.keyCount do
        IO.FS.writeBinFile (dir / f) (← IO.FS.readBinFile (source / f))
      IO.println s!"{file}: refused with the {errors.size} recorded diagnostics, archived files"
      return #[]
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
def writePanels (dir : System.FilePath) (name : String) (P : MotionPanels)
    (archive : Option System.FilePath := none) : IO (Array String) := do
  let mut errors := #[]
  for (file, Q) in renditions name P do
    errors := errors ++ (← writeRendition archive dir file Q)
  return errors

namespace TDCSGTests.Motions

/-- Require a complete flat export before moving any files into place. -/
def checkFiles (dir : System.FilePath) (motions : Array (String × MotionPanels)) : IO Unit := do
  let mut files : Array String := #[]
  for (name, P) in motions do
    for (file, Q) in renditions name P do
      files := files ++ renditionFiles file Q.keyCount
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

/-- Strip trailing separators and single dots so the final metadata check sees the link itself.
Leave every intermediate component, including `..`, for the file system to resolve. -/
private def destination (path : System.FilePath) : IO System.FilePath := do
  let mut dir := path
  for _ in [:path.toString.length + 1] do
    if dir.fileName.isSome || dir.toString == "." then return dir
    if dir.toString.endsWith ".." then return dir
    let some parent := dir.parent | break
    dir := parent
  throw <| IO.userError s!"expected a named output directory: {path}"

/-- Return true for a directory and false for a missing path. Refuse a final symbolic link. -/
private def outputExists (dir : System.FilePath) : IO Bool := do
  try
    unless (← dir.symlinkMetadata).type == .dir do
      throw <| IO.userError s!"expected an output directory: {dir}"
    return true
  catch
    | .noFileOrDirectory .. => return false
    | e => throw e

/-- Install the complete set under exclusive access. Try every recovery action on failure. -/
private def install (move : System.FilePath → System.FilePath → IO Unit)
    (stage dir backup : System.FilePath) : IO Unit := do
  unless ← outputExists dir do
    move stage dir
    return
  let files ← stage.readDir
  let prior ← files.filterM fun entry => existing (dir / entry.fileName)
  IO.FS.createDir backup
  let saved ← IO.mkRef #[]
  let installed ← IO.mkRef #[]
  try
    for entry in prior do
      move (dir / entry.fileName) (backup / entry.fileName)
      saved.modify (·.push entry.fileName)
    for entry in files do
      move entry.path (dir / entry.fileName)
      installed.modify (·.push entry.fileName)
  catch e =>
    let mut failures := #[]
    for file in ← installed.get do
      try IO.FS.removeFile (dir / file)
      catch err => failures := failures.push s!"remove {dir / file}: {err}"
    for file in ← saved.get do
      try move (backup / file) (dir / file)
      catch err => failures := failures.push s!"restore {backup / file} to {dir / file}: {err}"
    if failures.isEmpty then
      try IO.FS.removeDir backup
      catch err => failures := failures.push s!"remove {backup}: {err}"
    unless failures.isEmpty do
      let details := String.intercalate "\n" failures.toList
      throw <| IO.userError s!"{e}\nrecovery incomplete, inspect {backup} and {dir}\n{details}"
    throw e
  try IO.FS.removeDirAll backup
  catch e => IO.eprintln s!"installed {dir}, could not remove backup {backup}: {e}"

/-- Export with a supplied rename operation. Tests can fail individual file moves. -/
def exportMotionsWith (move : System.FilePath → System.FilePath → IO Unit)
    (path : System.FilePath) (motions : Array (String × MotionPanels))
    (archive : Option System.FilePath := none) : IO (Array String) := do
  let dir ← destination path
  discard <| outputExists dir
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
      let es ← writePanels stage name P archive
      errors := errors ++ es
      IO.println s!"{name}: {P.keyCount} keys, {es.size} errors"
    if errors.isEmpty then
      checkFiles stage motions
      install move stage dir (parent / s!".motion-backup-{nonce}")
    return errors
  finally
    if ← stage.pathExists then
      try IO.FS.removeDirAll stage
      catch e => IO.eprintln s!"could not remove staging directory {stage}: {e}"

/-- Export registered pictures with distinct file stems. Check every rendition before installing
the set. On a motion error, discard the staging files and return all messages. With an `archive`,
take the files of the recorded refusals from there (`archivedRenditions`). -/
def exportMotions (dir : System.FilePath) (motions : Array (String × MotionPanels))
    (archive : Option System.FilePath := none) : IO (Array String) :=
  exportMotionsWith IO.FS.rename dir motions archive

end TDCSGTests.Motions

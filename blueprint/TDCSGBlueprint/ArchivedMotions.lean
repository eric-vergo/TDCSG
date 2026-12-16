/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import PILeanVerso
import TDCSGFigures

/-!
# Serving the archived animations

The animations of the site are archived files: `blueprint/animations/published` holds them with
the manifest they were published with. The generator gives these files, byte for byte, to the pages
and to the figures folder, at the addresses they have always had. PILean draws every other figure.

PILean's own wrapper `PILeanVerso.withFigures` draws each figure it publishes and puts a new source
record in each file, so it cannot serve a file from an archive, and its strict checks refuse the
narrow renditions listed in `TDCSGTests.Motions.archivedRenditions`. `withArchive` follows that
wrapper, with PILean's functions, and differs in what it does with the figures of the archive:

* their files are those of the archive, each checked against its SHA-256, its format and the source
  record that the archive's manifest lists;
* the current drawing only supplies what a page shows around them: the moving picture as nodes,
  the captions and the table of steps. `scripts/check-pages.py` compares each picture shown in a
  page with the archived file;
* they are not in the folder's `manifest.json`, whose format the records of the archived files
  precede. The archive's manifest is published as `archived-animations.json`;
* their pages say so (`archiveNote`).
-/

namespace TDCSGBlueprint

open Lean Verso Doc Genre Manual PILean PILean.Trust PILeanVerso

/-- The files of the archive, by path, with their entries in its manifest. -/
abbrev Archive := Std.HashMap String BuiltFile

/-- Read the archive in `dir`. Every file must be there and be as the manifest describes it. -/
def readArchive (dir : System.FilePath) : IO Archive := do
  let entries ← IO.ofExcept (Manifest.parse (← IO.FS.readBinFile (dir / manifestName)))
  let mut archive : Archive := {}
  for entry in entries do
    let file : BuiltFile := { entry, bytes := ← IO.FS.readBinFile (dir / entry.path) }
    unless builtVerdict file == .ok do
      throw <| IO.userError s!"{entry.path}: {(builtVerdict file).text}"
    archive := archive.insert entry.path file
  return archive

/-- The declarations with files in the archive. -/
def Archive.decls (archive : Archive) : Std.HashSet String :=
  archive.fold (fun s _ f => s.insert f.entry.decl) {}

/-- The commit that the archived files record. -/
def Archive.commit? (archive : Archive) : Option String :=
  (archive.toArray[0]?).bind (·.2.entry.commit)

/-- The animations whose narrow version PILean's strict layout check refuses, so that it gives no
moving picture for the page. -/
def refusedNarrow : List (String × Plane.MotionPanels) := [
  ("TDCSGFigures.wordLoop1", TDCSGFigures.wordLoop1),
  ("TDCSGFigures.wordLoop2", TDCSGFigures.wordLoop2),
  ("TDCSGFigures.wordLoop3", TDCSGFigures.wordLoop3),
  ("TDCSGFigures.Levels.terminalCrossing", TDCSGFigures.Levels.terminalCrossing)]

/-- The moving picture of the narrow version of an animation of `refusedNarrow`, drawn at the check
level that reports layout problems and does not stop at them. `scripts/check-pages.py` requires it
to be the picture of the archived file. -/
def refusedNarrowPage? (decl : String) : Option MotionData := do
  let P ← refusedNarrow.lookup decl
  let outputs := SiteOutputs.siteOutputs { P with checks := .warn }
  (← outputs.find? fun o => o.format == .svg && o.name == "-narrow").motionPage ()

/-- The archived files of the figure `e`, one for each file that PILean would write for it. The
drawing itself supplies the moving pictures that the pages put inline. -/
def Archive.figure (archive : Archive) (e : FigureEntry) : Except String SiteFigure := do
  -- Every call of `e.outputs` lays the whole animation out again.
  let outputs := e.outputs ()
  let some first := outputs[0]? | throw s!"{e.decl}: no files"
  let mut files := #[]
  for o in outputs do
    let path ← outputPath e.toSourceData o
    let some built := archive[path]? | throw s!"{path}: not in the archive"
    let mut motion := if o.format == .svg then o.motionPage () else none
    if o.format == .svg && o.name == "-narrow" && motion.isNone then
      motion := refusedNarrowPage? e.decl
    if o.format == .svg && (o.name == "" || o.name == "-narrow") && motion.isNone then
      throw s!"{path}: no moving picture for the page"
    files := files.push {
      name := o.name, format := o.format, built, motion, textEngine := o.textEngine,
      renderer := s!"PILean {built.entry.version}, archived" }
  let listed := archive.fold (fun n _ f => if f.entry.decl == e.decl then n + 1 else n) 0
  unless files.size == listed do
    throw s!"{e.decl}: {listed} files in the archive, {files.size} expected"
  return { source := e.toSourceData, files, standing := first.standing, trusted := first.trusted,
           checker := first.checker, floating := first.floating () }

/-- The note above the page of an archived animation. -/
def archiveNote (commit : String) : Doc.Block Manual :=
  .para #[.text s!"This animation is an archived file. Its files were drawn at the revision \
    {commit.take 12} of this repository and are served unchanged, so their source records name \
    that revision and the line of the declaration there. Where they record a linked theorem, the \
    current PILean reads it as unchecked. The standing, the code and any theorem below are those \
    of the current declaration. The archived files are listed in ",
    .link #[.text "the manifest they were published with"] "archived-animations.json",
    .text ", not in the manifest of the current figures. PILean's present layout checks refuse \
      the narrow versions of four animations, where labels lie over lines: the three words of \
      chapter 3 and the crossing of chapter 6."]

/-- Render the figures of `doc`: those of the archive from its files, the others with PILean. -/
def renderWithArchive (archive : Archive) (entries : Array FigureEntry)
    (used : Array FigureUse) (opts : SiteOptions) : Except String SiteRender := do
  let archived := archive.decls
  let site ← renderSite entries (used.filter (!archived.contains ·.decl)) opts
  let mut site := site
  for d in usedDecls used do
    unless archived.contains d do continue
    let some e := entries.find? (·.decl == d) | throw s!"{d}: no figure of that name"
    let fig ← archive.figure e
    for u in used do
      if u.decl == d then
        if let some t := u.proves then
          if let some why := provesProblem? d fig.standing t then throw why
    let problems := inlineProblems d { decl := d } fig.files opts.inlineLimit
    unless problems.isEmpty do throw ("\n".intercalate problems.toList)
    site := { site with figures := site.figures.insert d fig }
  for d in archived do
    unless site.figures.contains d do throw s!"{d}: in the archive, but not in the site"
  return site

/-- Every file of the site's figures folder: the rendered and the archived ones. -/
def folderFiles (archive : Archive) (site : SiteRender) : Array BuiltFile :=
  site.files ++ archive.toArray.map (·.2)

/-- The differences between the figures folder `dir` and the render with its archived files. -/
def checkFigures (archive : Archive) (site : SiteRender) (dir : System.FilePath) :
    IO (Array String) := do
  checkLines (folderFiles archive site) site.manifest.toUTF8 (← IO.FS.realPath dir)

/-- What is wrong with the pages of the archived animations: each must state the standing of the
current declaration and exactly its archived files, every one with the verdict `ok`. -/
def checkArchivedPages (archive : Archive) (site : SiteRender) (out : System.FilePath) :
    IO (Array String) := do
  let stated ← pageStatedRef.get
  let mut problems := #[]
  for d in archive.decls do
    let some fig := site.figures[d]? | problems := problems.push s!"{d}: not rendered"
    let some s := stated[d]? | problems := problems.push s!"{d}: no page"
    let files := fig.files.map fun f =>
      (f.built.entry.path, f.built.entry.bytes, f.built.entry.sha256, Verdict.ok.text)
    unless s.standing == (fig.standing.word, fig.standing.theorems) && s.files == files do
      problems := problems.push s!"{d}: its page does not state its standing and archived files"
    let page := s.path.foldl (· / ·) (out / "html-multi") / "index.html"
    unless (← IO.FS.readFile page).contains "This animation is an archived file." do
      problems := problems.push s!"{d}: its page does not say that the files are archived"
  return problems

/-- PILean's `PILeanVerso.withFigures` for a site whose animations come from `archive` (see the
module documentation). The figures' pages must show the code and the statements: a missing source,
like any failed check, stops the build. `--check-figures DIR` compares a folder with the render
and the archive without building the site. -/
def withArchive (archive : Archive) (doc : Part Manual) (figures : SiteFigures)
    (args : List String) (generate : Part Manual → List String → IO UInt32)
    (options : SiteOptions := {}) : IO UInt32 := do
  let fail (lines : Array String) : IO UInt32 := do
    for l in lines do IO.eprintln s!"figures: {escapeControl l}"
    return 1
  let w ← match parseWrapperArgs options args with
    | .ok w => pure w
    | .error e => discard <| fail #[e]; return 2
  let opts := { w.options with commit := w.options.commit <|> (← headCommit?) }
  let used := usedFigures doc
  let (pages, headers, _) ← match ← figures.displayData true with
    | .ok p => pure p
    | .error e => return ← fail #[e]
  let site ← match renderWithArchive archive figures.entries used opts with
    | .ok s => pure { s with pages }
    | .error e => return ← fail (e.splitOn "\n").toArray
  for l in site.warnings do IO.eprintln s!"figures: warning: {escapeControl l}"
  if let some dir := w.checkDir then
    let lines ← checkFigures archive site dir
    for l in lines do IO.println (escapeControl l)
    if lines.isEmpty then
      IO.println s!"ok: {(folderFiles archive site).size} figure files match"
    return if lines.isEmpty then 0 else 1
  let decls := usedDecls used
  docCodeRef.set (docCodes doc)
  let mut problems ← prepare (pageModules site decls)
  -- Record the source that each page must show, before the generator runs: the statement of each
  -- theorem, the figure and the declarations it uses. `page_check.py` reads the record.
  let mut sources := #[]
  for name in decls do
    let some fig := site.figures[name]? | problems := problems.push s!"{name}: not rendered"
    if let some m := pageDataProblem? name fig pages[name]? then problems := problems.push m
    let some p := pages[name]? | problems := problems.push s!"{name}: missing page data"
    let mut rows : Array (String × String) := #[]
    let shownHash (leaves : Array SubVerso.Highlighting.Highlighted) : String :=
      let text := (String.join (leaves.toList.map leafText)).trimAscii.toString
      if text.isEmpty then "" else Sha256.hex (Sha256.hashString text)
    for d in p.theorems.map (·.decl) ++ #[p.figure] ++ p.related, i in [:1000000] do
      let some hl ← declCode? d
        | problems := problems.push s!"{d.name}: no matching source for {d.file} at line {d.line}"
      if i < p.theorems.size then
        let header? := headers[(name, d.name, d.sourceHash)]?
        let expected := (header?.map (·.2.2)).getD d.sourceHash
        if shownHash (shownTheorem hl header?) != expected then
          problems := problems.push s!"{d.name}: displayed theorem differs from its source"
        rows := rows.push (d.name, expected)
      else rows := rows.push (d.name, shownHash (shownCode hl false).1)
    sources := sources.push (name, toJson rows)
  unless problems.isEmpty do return ← fail problems
  let generator := ((← IO.appPath).fileName.getD "").takeWhile
    (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.') |>.toString
  let site := { site with provenance := {
    toolchain := Lean.versionString, pileanVersion := PILean.version,
    packages := ← drawingPackages, commit := opts.commit, generator, flags := figureFlags opts,
    ciRun := ← Informal.Commands.ciRunHref? } }
  let archived := archive.decls
  let page (d : String) (explorer : Bool) : Doc.Block Manual :=
    let page := pageBlocks.page d explorer
    if archived.contains d then .concat #[archiveNote (archive.commit?.getD ""), page] else page
  let blocks := { pageBlocks with page }
  statementHeadersRef.set headers
  siteRef.set (some site)
  unlinkedRef.set {}
  pageStatedRef.set {}
  let code ← try generate (withPages blocks doc decls #[]) w.rest
    finally
      statementHeadersRef.set {}
      siteRef.set none
      docCodeRef.set #[]
      highlightedRef.set {}
      sourcesRef.set {}
  for n in (← unlinkedRef.get).toArray.qsort (· < ·) do
    IO.eprintln s!"figures: warning: {escapeControl n} has no place in the site to link to"
  if code != 0 then return code
  let out := outputDir w.rest
  let mut lines ← checkFigures archive site
    (out / "html-multi" / "-verso-data" / figureFolder)
  if lines.isEmpty then
    lines := (← checkPages site (decls.filter (!archived.contains ·)) out) ++
      (← checkArchivedPages archive site out)
  unless lines.isEmpty do return ← fail lines
  let record := (Json.mkObj sources.toList).compress
  IO.FS.writeFile (out / "pilean-sources.json") record
  IO.FS.writeFile (out / "html-multi" / "-verso-data" / "pilean-sources.json") record
  return 0

end TDCSGBlueprint

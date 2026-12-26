/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude Opus 5.5
-/
import VersoBlueprint.PreviewManifest
import PILeanVerso
import TDCSGBlueprint
import TDCSGBlueprint.Figures
import TDCSGBlueprint.FigureSource
import TDCSGFigures.FilmFigures

open Verso Doc Verso.Genre.Manual

/-- Figure pages of earlier versions of the site and the pages of the figures that replaced them:
`(old declaration, new declaration)`. -/
def movedFigures : List (String × String) :=
  [("TDCSGFigures.wordTrace", "TDCSGFigures.FilmFigures.word1"),
    ("TDCSGFigures.wordLoop1", "TDCSGFigures.FilmFigures.word1"),
    ("TDCSGFigures.wordLoop2", "TDCSGFigures.FilmFigures.word2"),
    ("TDCSGFigures.wordLoop3", "TDCSGFigures.FilmFigures.word3"),
    ("TDCSGFigures.orbitRadius", "TDCSGFigures.FilmFigures.oneMorePlace"),
    ("TDCSGFigures.generatorStep", "TDCSGFigures.FilmFigures.buildingAMove"),
    ("TDCSGFigures.wordSteps", "TDCSGFigures.FilmFigures.buildingAMove"),
    ("TDCSGFigures.chordPieces", "TDCSGFigures.FilmFigures.cutSlideRepeat"),
    ("TDCSGFigures.exchangedIntervals", "TDCSGFigures.FilmFigures.cutSlideRepeat"),
    ("TDCSGFigures.chordOrbit", "TDCSGFigures.FilmFigures.cutSlideRepeat"),
    ("TDCSGFigures.Lift.changeOfFrame", "TDCSGFigures.FilmFigures.holdThePoint"),
    ("TDCSGFigures.Lift.framePair", "TDCSGFigures.FilmFigures.holdThePoint"),
    ("TDCSGFigures.Lens.lensEstimate", "TDCSGFigures.FilmFigures.tipAndLine"),
    ("TDCSGFigures.Lens.lensRadius", "TDCSGFigures.FilmFigures.tipAndLine"),
    ("TDCSGFigures.Levels.terminalZoom", "TDCSGFigures.FilmFigures.walkMeetsWall"),
    ("TDCSGFigures.Levels.terminalCrossing", "TDCSGFigures.FilmFigures.walkMeetsWall"),
    ("TDCSGFigures.Levels.levelWinding", "TDCSGFigures.FilmFigures.wallsKeepComing"),
    ("TDCSGFigures.Confinement.walkToLeaf", "TDCSGFigures.FilmFigures.runningOutOfRoom"),
    ("TDCSGFigures.Confinement.componentOfZero", "TDCSGFigures.FilmFigures.theBox"),
    ("TDCSGFigures.coordinateBox", "TDCSGFigures.FilmFigures.theBox")]

/-- Chapter pages of earlier versions of the site and the pages that hold their subjects:
`(old folder, new folder)`. A folder stands before those inside it. -/
def movedChapters : List (String × String) :=
  [("Two-disks-and-the-critical-radius", "Two-disks"),
    ("Part-I", "The-chord-that-never-repeats"),
    ("The-chord-and-its-three-words", "The-chord-that-never-repeats"),
    ("Part-II", "Following-the-centers"),
    ("Lift-to-integer-labels", "Following-the-centers"),
    ("The-lens-estimate", "Walls"),
    ("Good-levels", "Walls"),
    ("Confinement", "Boxed-in"),
    ("Proof-of-the-main-theorem", "Boxed-in"),
    ("Other-orders", "Infinite-orbits-for-eighths___-tenths-and-twelfths"),
    ("Other-orders/Computing-a-single-orbit",
      "Infinite-orbits-for-eighths___-tenths-and-twelfths"),
    ("Other-orders/What-a-certificate-adds", "Walls-again"),
    ("Verification/Software-and-typeface-credits", "Verification"),
    ("Figures-and-their-theorems", "Figures"),
    ("Figures-and-their-theorems/Theorems-front", "Figures"),
    ("Figures-and-their-theorems/Theorems-chord", "Figures"),
    ("Figures-and-their-theorems/Theorems-lift", "Figures"),
    ("Figures-and-their-theorems/Theorems-levels", "Figures"),
    ("Figures-and-their-theorems/Theorems-confinement", "Figures"),
    ("Figures-and-their-theorems/Theorems-other-orders", "Figures"),
    ("Figures-and-their-theorems/Theorems-compound", "Figures"),
    ("Figures-and-their-theorems/Theorems-disks", "Figures"),
    ("Figures-and-their-theorems/Theorems-part-one", "Figures"),
    ("Figures-and-their-theorems/Theorems-part-two", "Figures"),
    ("Figures-and-their-theorems/Theorems-main", "Figures"),
    ("Figures-and-their-theorems/Theorems-lens", "Figures")]

/-- A page at `<old>/` that sends the reader to `<new>/`, both relative to one folder: a refresh
without script and a link, so that addresses of earlier versions of the site keep working. `what`
names the kind of page. -/
def movedPage (what old new : String) : String :=
  let up := String.join ((old.splitOn "/").map fun _ => "../")
  s!"<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><title>{old}</title>" ++
    s!"<meta http-equiv=\"refresh\" content=\"0; url={up}{new}/\">" ++
    s!"<link rel=\"canonical\" href=\"{up}{new}/\"></head><body><p>This {what} is now at " ++
    s!"<a href=\"{up}{new}/\">{new}/</a>.</p></body></html>\n"

/-- The selector with which Verso Blueprint's stylesheet asks, for many of its rules, whether a page
has the side-by-side layout: whether anything in the page is this `meta` element. -/
def layoutQuery : String :=
  "html:has(meta[name=\"verso-blueprint-default-style\"][content=\"sbs\"])"

/-- A selector for the same element, of the same weight, that needs no search: `html` is not a
`meta` element. -/
def layoutKnown : String :=
  "html:not(meta[name=\"verso-blueprint-default-style\"][content=\"sbs\"])"

/-- In every page under `dir` that has the side-by-side layout, `layoutQuery` becomes `layoutKnown`.
One of the rules is a scope around the whole text; for it Chromium searches the page again for each
element that it draws anew, and while a film plays, that is at every frame: a long page then shows a
few frames in a second and hardly answers a click. The result is the number of pages changed. -/
partial def settleLayout (dir : System.FilePath) : IO Nat := do
  let mut n := 0
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      n := n + (← settleLayout entry.path)
    else if entry.path.extension == some "html" then
      let text ← IO.FS.readFile entry.path
      let parts := text.splitOn layoutQuery
      let layout := "<meta name=\"verso-blueprint-default-style\" content=\"sbs\""
      if parts.length > 1 && (text.splitOn layout).length > 1 then
        IO.FS.writeFile entry.path (layoutKnown.intercalate parts)
        n := n + 1
  return n

/-- `settleLayout` as a step of the generator. It runs before the generator records the digests of the
pages that show the kernels' answers, which `scripts/publication.py` compares. -/
def settlePages : Informal.PreviewManifest.BlueprintExtraStep := fun prepared => do
  let n ← settleLayout (prepared.config.toConfig.destination / "html-multi")
  if n == 0 then
    throw <| IO.userError "no page has the layout selector of Verso Blueprint's stylesheet \
      (`layoutQuery`): the pages would play their films slowly, or `settleLayout` is not needed"

/-- Generate the site: the figures of `TDCSGFigures` through PILean (`PILeanVerso.withFigures`,
with links to Lean declarations into the site itself and source links to the repository), and the
checked blueprint, each figure with its source line folded (`TDCSGBlueprint.FigureSource`); then
the selectors of the layout (`settleLayout`) and the pages of figures and chapters that moved
(`movedFigures`, `movedChapters`). -/
def main (args : List String) : IO UInt32 := do
  -- Draws the films side by side; the generator then finds their files (`SiteFilm.files`) drawn.
  let drawn ← TDCSGFigures.FilmFigures.siteFilms.mapM fun (_, film) =>
    IO.asTask (IO.lazyPure fun _ => film.files.get.size)
  for task in drawn do
    let _ ← IO.ofExcept task.get
  let css := (← IO.FS.readFile "blueprint/figures.css") ++ (← IO.FS.readFile "blueprint/book.css")
  let js := (← IO.FS.readFile "blueprint/verification.js") ++ (← IO.FS.readFile "blueprint/book.js")
  let files : List (System.FilePath × String) := [
    ("blueprint/notices", "notices"),
    (".lake/packages/verso/LICENSE", "Apache-2.0.txt"),
    (".lake/packages/verso/static-web/search/licenses.md", "search-notices.txt"),
    (".lake/packages/leantex/fonts/newcomputermodern/License.txt", "NewCM-license.txt"),
    (".lake/packages/leantex/fonts/LPPL-1.3c.txt", "LPPL-1.3c.txt")]
  let code ← PILeanVerso.withFigures (%doc TDCSGBlueprint) TDCSGBlueprint.figureTable args
    (options := { leanLinks := .site, repo := some "https://github.com/eric-vergo/TDCSG" })
    fun doc args =>
      Informal.PreviewManifest.blueprintMainWithPreviewData doc args
        (extensionImpls := TDCSGBlueprint.FigureSource.withFoldedSources extension_impls%)
        (extraSteps := [settlePages])
        (config := { extraFilesHtml := files, extraCss := {⟨css⟩}, extraJs := {⟨js⟩} })
        (sideBySide := true)
        (sidebar? := some
          { links := #[{ label := "Source", href := "https://github.com/eric-vergo/TDCSG" }] })
  if code == 0 then
    let pages := PILeanVerso.outputDir args / "html-multi"
    for (what, dir, moved) in
        [("figure", pages / "Figures", movedFigures), ("chapter", pages, movedChapters)] do
      for (old, new) in moved do
        if !(← System.FilePath.pathExists (dir / old)) then
          IO.FS.createDirAll (dir / old)
          IO.FS.writeFile (dir / old / "index.html") (movedPage what old new)
  return code

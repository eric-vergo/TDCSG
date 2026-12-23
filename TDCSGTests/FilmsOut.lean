/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import PILeanVersoManual.Player
import TDCSGFigures.FilmFigures

/-!
# What the browser checks of the films expect

`writeFilms DIR` writes, for each film that a page of the site shows (`siteFilms`), the pictures
that a reader must see: at each pause point, at the still that stands for the film, and at its end,
in both themes. Each is drawn directly from the scene at that time (`Scene.at`), without the
animated file, so that a fault in the animated file shows as a difference. `scenes.json` has the
times, the captions as words and the number of formulas in them.

The files are those that PILean's `tools/site/scene_page_browser.py` reads: `ID-k-light.svg` and
`ID-k-dark.svg` for the pause points `k = 0, …, n - 1`, the still (`k = n`) and the end
(`k = n + 1`), where `ID` is the film's name in `siteFilms`, that of its files in the site.
`scripts/site_scenes.py` calls it.
-/

open PILean TDCSGFigures.Films TDCSGFigures.FilmFigures

namespace TDCSGTests.FilmsOut

/-- The entry of a film in `scenes.json`. -/
def entry (id : String) (s : Scene Num) (poster : Rat) : Lean.Json :=
  let steps := PILeanVerso.FilmStep.ofPauses
    (s.pauses.toArray.map fun (n, t, caption) => (n, t, caption, ""))
    |>.map ({ · with math := true })
  let time := fun (t : Rat) => Lean.toJson (Exact.toFloat t)
  let formulas : Nat := steps.foldl (fun n k => n + (k.runs.filter (·.1)).size) 0
  .mkObj [("id", id), ("dur", time s.dur), ("cycle", time s.dur), ("poster", time poster),
    ("loops", s.loop.isSome), ("pauses", .arr (steps.map (time ·.time))),
    ("captions", .arr (steps.map fun k => .str k.captionWords)),
    ("formulas", Lean.toJson formulas)]

/-- Writes the pictures of one film and returns its entry. -/
def writeFilm (dir : System.FilePath) (id : String) (f : Trust.SceneFigure Num) : IO Lean.Json := do
  let s := f.scene
  let some poster := s.poster | throw <| IO.userError s!"{id}: no still"
  for (t, k) in (s.pauses.map (·.2.1) ++ [poster, s.dur]).zipIdx do
    for (theme, look) in [("light", f.options.light), ("dark", f.options.dark)] do
      match (s.at t).toSvg { theme := look, engine := f.options.engine } with
      | .ok text => IO.FS.writeFile (dir / s!"{id}-{k}-{theme}.svg") text
      | .error e => throw <| IO.userError s!"{id} at {t}: {e}"
  return entry id s poster

/-- Writes the films of the site to the new folder `dir`, which replaces a folder of an earlier
run. -/
def writeFilms (dir : System.FilePath) : IO Unit := do
  if ← (dir / "scenes.json").pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let entries ← siteFilms.mapM fun (id, f) => do
    IO.println s!"{id}: {f.figure.scene.pauses.length} steps"
    writeFilm dir id f.figure
  IO.FS.writeFile (dir / "scenes.json") (Lean.Json.arr entries.toArray).pretty

end TDCSGTests.FilmsOut

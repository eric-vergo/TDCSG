/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import PILeanVersoManual.Plain
import TDCSGFigures.Films

/-!
# Previews of the films

`tdcsg-film-preview [--out DIR] [NAME …]` writes for each film named (all of
`TDCSGFigures.Films.films` when none is named), to `DIR` (`out` by default):

* `NAME.html`, a page that needs no other file, with the film in the player of the site and in the
  look of the site (`blueprint/book.css`, read from the working folder);
* `NAME.svg`, the film as one animated file, which shows its still under reduced motion.

It prints the length of each film, its pause points and the objects that the writer follows by
samples, and exits with status 1 if a film cannot be written.
-/

namespace TDCSGFilmPreview

open PILean TDCSGFigures.Films

/-- What the page needs beside the stylesheets of the figures and of the book. -/
def pageCss : String :=
  "html{color-scheme:light dark}body{margin:0;padding:1.5rem 1rem;box-sizing:border-box}\
  main{max-width:42rem;margin:0 auto}h1{font:400 1.5rem/1.2 var(--td-type);text-align:center}"

/-- The page of a film. -/
def page (book : String) (f : Film) (w : Scene.WebData) : Except String String := do
  let figure ← PILeanVerso.sceneFigure { web := w, id := f.name, caption := f.caption }
  return "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">" ++
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" ++
    s!"<title>{w.title}</title>" ++ PILeanVerso.sceneHead.render ++
    s!"<style>{book}</style><style>{pageCss}</style></head><body><main><h1>{w.title}</h1>" ++
    figure.render ++ "</main></body></html>\n"

/-- Writes one film. -/
def write (dir : System.FilePath) (book : String) (f : Film) : IO Bool := do
  match f.scene.web (filmOptions f.name f.scene) with
  | .error e => IO.eprintln s!"{f.name}: {e}"; return false
  | .ok w =>
    IO.FS.writeFile (dir / s!"{f.name}.svg") w.svg
    match page book f w with
    | .error e => IO.eprintln s!"{f.name}: {e}"; return false
    | .ok text =>
      IO.FS.writeFile (dir / s!"{f.name}.html") text
      IO.println s!"{f.name}: {Exact.toFloat w.dur} s, {w.live.utf8ByteSize / 1000} kB, \
        {w.width} × {w.height} px, still at {Exact.toFloat w.posterTime} s"
      for p in w.pauses do IO.println s!"  {Exact.toFloat p.time} s  {p.name}: {p.caption}"
      IO.println s!"  followed by samples: {", ".intercalate w.sampled.toList}"
      return true

/-- See the module docstring. -/
def run (args : List String) : IO UInt32 := do
  let (dir, names) := match args with
    | "--out" :: d :: rest => (d, rest)
    | rest => ("out", rest)
  let known := films.map (·.name)
  if let some n := names.find? (!known.contains ·) then
    IO.eprintln s!"no film {n}; the films are {", ".intercalate known}"
    return 1
  IO.FS.createDirAll dir
  let book ← IO.FS.readFile "blueprint/book.css"
  let mut good := true
  for f in films do
    if names.isEmpty || names.contains f.name then good := (← write dir book f) && good
  return if good then 0 else 1

end TDCSGFilmPreview

/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := TDCSGFilmPreview.run args

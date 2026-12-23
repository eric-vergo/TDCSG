/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import PILeanVersoManual.Plain
import TDCSGFigures.Films
import TDCSGFigures.Films.Samples

/-!
# Previews of the films

`tdcsg-film-preview [--out DIR] [NAME …]` writes for each film named (all of
`TDCSGFigures.Films.films` when none is named; a sample of `TDCSGFigures.Films.Samples` only when it is
named), to `DIR` (`out` by default):

* `NAME.html`, a page that needs no other file, with the film in the player of the site and in the
  look of the site (`blueprint/book.css`, read from the working folder);
* `NAME.svg`, the film as one animated file, which shows its still under reduced motion.

It prints the length of each film, its pause points and the objects that the writer follows by
samples, and exits with status 1 if a film cannot be written.

With `--look K` it writes no page, which takes long for a film with many tracked values, but only
sheets of pictures, `NAME-look-1.png` and so on: the picture at each pause point and `K` pictures
between two of them, in rows of three from the left, nine to a sheet. It prints the times of the
pictures. `--at T,T,…` takes the pictures at the times `T` in seconds instead, `--dark` takes the dark
theme, and `--list` prints the names. In these pictures a translucent area is paler than in a browser,
which mixes the colors in another way.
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

/-- The options of the program. -/
structure Options where
  /-- The folder of the files. -/
  dir : String := "out"
  /-- The number of pictures between two pause points, for sheets of pictures. -/
  look : Option Nat := none
  /-- The times of the pictures of the sheets. -/
  times : List Rat := []
  /-- Whether the sheets are in the dark theme. -/
  dark : Bool := false
  /-- Whether only the names are printed. -/
  list : Bool := false
  /-- The names of the films. -/
  names : List String := []

/-- The number that a decimal numeral with digits after the point, or without them, writes. -/
def decimal? (s : String) : Option Rat :=
  match s.splitOn "." with
  | [a] => a.toNat?.map fun n => (n : Rat)
  | [a, b] => do
    let n ← (a ++ b).toNat?
    return (n : Rat) / (10 ^ b.length : Nat)
  | _ => none

/-- The options that the arguments give. -/
def parse (o : Options) : List String → Except String Options
  | [] => .ok o
  | "--out" :: d :: rest => parse { o with dir := d } rest
  | "--look" :: k :: rest =>
    match k.toNat? with
    | some k => parse { o with look := some k } rest
    | none => .error s!"--look needs a number, not {k}"
  | "--at" :: ts :: rest =>
    match (ts.splitOn ",").mapM decimal? with
    | some ts => parse { o with times := ts, look := some 0 } rest
    | none => .error s!"--at needs times in seconds with commas between them, not {ts}"
  | "--dark" :: rest => parse { o with dark := true } rest
  | "--list" :: rest => parse { o with list := true } rest
  | a :: rest =>
    if a.startsWith "--" then .error s!"no option {a}, or it needs a value"
    else parse { o with names := o.names ++ [a] } rest

/-- The times of the pictures of a film with the pause points `ps`: `k` between two of them. -/
def lookTimes (k : Nat) (ps : List Rat) : List Rat :=
  ((0 :: ps).zip ps).flatMap fun (a, b) =>
    (List.range (k + 1)).map fun (i : Nat) => a + (b - a) * ((i : Rat) + 1) / ((k : Rat) + 1)

/-- The number of pictures in a row of a sheet. -/
def columns : Nat := 3

/-- The pictures side by side in rows. -/
def sheetOf (ims : List Image) : Image :=
  let w := ims.foldl (fun m im => max m im.width) 0
  let h := ims.foldl (fun m im => max m im.height) 0
  let rows := (ims.length + columns - 1) / columns
  let ground := Image.generate .rgba (columns * (w + 4)) (rows * (h + 4)) fun _ _ k =>
    if k == 3 then 255 else 128
  ims.zipIdx.foldl (init := ground) fun g (im, i) =>
    g.paste im ((i % columns * (w + 4) + 2 : Nat) : Int) ((i / columns * (h + 4) + 2 : Nat) : Int)

/-- Writes the sheets of one film. -/
def writeLook (o : Options) (f : Film) : IO Bool := do
  let problems := f.scene.check
  for p in problems do IO.eprintln s!"{f.name}: {repr p}"
  let web := filmOptions f.name f.scene
  let theme := if o.dark then web.dark else web.light
  let ts := if o.times.isEmpty then lookTimes (o.look.getD 0) (f.scene.pauses.map (·.2.1))
    else o.times
  let mut ims := []
  let mut good := problems.isEmpty
  for (pic, t) in (f.scene.atAll ts).zip ts do
    let d := pic.drawing { theme, engine := .tex, background := true }
    for e in d.errors do
      IO.eprintln s!"{f.name}, at {Exact.toFloat t} s: {e}"
      good := false
    ims := ims ++ [Picture.Impl.imageOf d 1]
  let perSheet := 3 * columns
  for i in [0:(ts.length + perSheet - 1) / perSheet] do
    let file := s!"{f.name}-look-{i + 1}.png"
    match (sheetOf ((ims.drop (i * perSheet)).take perSheet)).writePng with
    | .error e => IO.eprintln s!"{file}: {e}"; good := false
    | .ok bytes =>
      IO.FS.writeBinFile (System.FilePath.mk o.dir / file) bytes
      let shown := ((ts.drop (i * perSheet)).take perSheet).map fun t =>
        let name := (f.scene.pauses.find? (·.2.1 == t)).map (·.1)
        s!"{Exact.toFloat t}{name.elim "" (" " ++ ·)}"
      IO.println s!"{file}: {", ".intercalate shown}"
  return good

/-- See the module docstring. -/
def run (args : List String) : IO UInt32 := do
  let o ← match parse {} args with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 1
  let known := films ++ Samples.samples
  if o.list then
    for f in known do IO.println f.name
    return 0
  if let some n := o.names.find? (!(known.map (·.name)).contains ·) then
    IO.eprintln s!"no film {n}; the films are {", ".intercalate (known.map (·.name))}"
    return 1
  IO.FS.createDirAll o.dir
  let chosen := if o.names.isEmpty then films else known.filter (o.names.contains ·.name)
  let mut good := true
  if o.look.isSome then
    for f in chosen do good := (← writeLook o f) && good
  else
    let book ← IO.FS.readFile "blueprint/book.css"
    for f in chosen do good := (← write o.dir book f) && good
  return if good then 0 else 1

end TDCSGFilmPreview

/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := TDCSGFilmPreview.run args

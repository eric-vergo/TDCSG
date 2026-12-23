/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.GoldenTransferData

open TDCSG.Five TDCSG.Five.GoldenTransfer
open TDCSG.Physics.HiddenLocation.Crop (origin)

namespace GoldenTransferPlate

private def navy := "#091c30"
private def ink := "#142c3c"
private def aqua := "#65dfd7"
private def gold := "#ffd283"
private def ice := "#bcd6e4"
private def teal := "#087c78"
private def rule := "#c7d9df"

private def label (x y : Nat) (body color : String) (size : Nat := 19)
    (weight : Nat := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{body}</text>\n"

private def rect (x y w h radius : Nat) (color : String) : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{radius}' fill='{color}'/>\n"

private def circle (x y radius : Float) (fill stroke : String) (width : Float := 1) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{radius}' fill='{fill}' stroke='{stroke}' " ++
    s!"stroke-width='{width}'/>\n"

private def line (x y u v : Nat) (color : String) : String :=
  s!"<line x1='{x}' y1='{y}' x2='{u}' y2='{v}' stroke='{color}' stroke-width='1.4'/>\n"

private def arrow (x y u v : Nat) : String :=
  s!"<path d='M {x} {y} L {u} {v}' fill='none' stroke='{teal}' " ++
    "stroke-width='1.8' marker-end='url(#arrow)'/>\n"

/-- Physical positions are approximate only in the drawing. -/
private def point (q : Cyc) : Float × Float := Id.run do
  let mut x := 0.0
  let mut y := 0.0
  let cs := #[q.c0, q.c1, q.c2, q.c3]
  for j in [:4] do
    let t := 6.283185307179586 * j.toFloat / 5
    x := x + Float.cos t * cs[j]!.toFloat
    y := y + Float.sin t * cs[j]!.toFloat
  return (350 + 20*x, 406 - 20*y)

private def field (photo : Snapshot) (sites desired : Array Cyc) : String := Id.run do
  let mut body := label 44 54 "18    /    FIVEFOLD TRANSFER" aqua 17 700 ++
    label 44 103 "One orbit, a frozen observer" "#ffffff" 34 700 ++
    label 44 141 "At signed depth 84, some prescribed vertices are still missing." ice 18 ++
    line 110 406 590 406 "#28445a" ++ line 350 166 350 646 "#28445a" ++
    circle 350 406 240 "none" "#53768d" 1.1 ++
    circle 350 406 160 "none" "#8b7ebf" 1.6
  for q in sites do
    let (x, y) := point q
    body := body ++ circle x y 1.65 "#7495a8" "none"
  for q in desired do
    let (x, y) := point q
    if photo.sites.contains q then
      body := body ++ circle x y 4.0 aqua navy 0.65
    else
      body := body ++ circle x y 3.45 "none" gold 1.15
  return body ++
    label 570 260 "Training disk" "#b8ace9" 16 700 ++
    line 563 264 475 306 "#8b7ebf" ++
    label 553 193 "Test disk" ice 16 700 ++
    line 552 195 518 222 "#53768d" ++
    circle 51 683 3 "#7495a8" "none" ++ label 65 689 "Photographed" ice 17 ++
    circle 241 683 4 aqua "none" ++ label 255 689 "Target present" aqua 17 ++
    circle 445 683 4 "none" gold 1.2 ++ label 459 689 "Target absent" gold 17 ++
    label 44 730 "Physical coordinates q = φ⁶x/(1−ζ). Training used depth 67." ice 16

private def proof (training photo : Snapshot) (sites desired : Array Cyc) : String := Id.run do
  let trainRows := rows training 8
  let ports := hardware training trainRows 1
  let table := train .finite training ports trainRows
  let unseen := sites.filter fun x ↦ (table.lookup (word .finite photo ports x)).isNone
  let missing := desired.filter fun q ↦ !photo.sites.contains q
  let errors := sites.filter fun x ↦
    (table.lookup (word .finite photo ports x)).any (· != target x)
  let routePorts := hardware training trainRows 5
  let dictionary := trainRoutes .finite training routePorts trainRows
  let routeUnknown := [false, true].foldl (fun n route ↦
    let kept := (split routePorts route).2
    n + (sites.filter fun x ↦ !dictionary.contains (word .finite photo kept x)).size) 0
  return label 744 54 "PROOF DIAGRAM    /    FIXED PORTS AND BOUNDARY CUTS" teal 17 700 ++
    label 744 103 "Coverage and recognition" ink 34 700 ++
    label 744 143 "The ports and lookup are built once, before the crop grows." ink 18 ++
    rect 744 170 170 72 9 "#edf2f7" ++
    label 829 199 s!"{trainRows.size} training rows" ink 18 700 "middle" ++
    label 829 224 "Depth 67" ink 16 400 "middle" ++
    arrow 916 206 950 206 ++
    rect 957 170 181 72 9 "#e5f3f2" ++
    label 1047 199 s!"{ports.size} fixed ports" teal 18 700 "middle" ++
    label 1047 224 "Finite exterior phase" ink 16 400 "middle" ++
    arrow 1140 206 1174 206 ++
    rect 1181 170 175 72 9 "#edf2f7" ++
    label 1268 199 s!"{sites.size} test rows" ink 18 700 "middle" ++
    label 1268 224 "Depth 84" ink 16 400 "middle" ++
    label 744 291 "Rows with unseen keys" ink 19 ++
    label 1055 291 s!"{unseen.size}" ink 22 700 "end" ++
    label 744 325 "Errors on seen keys" ink 19 ++ label 1055 325 s!"{errors.size}" ink 22 700 "end" ++
    label 744 359 "Missing target sites" ink 19 ++
    label 1055 359 s!"{missing.size}" "#9b492c" 22 700 "end" ++
    label 1126 291 "Both loss routes" teal 18 700 ++
    label 1126 325 s!"{routeUnknown} unseen words" ink 18 ++
    line 744 394 1356 394 rule ++
    label 744 437 "First parallel boundary" ink 25 700 ++
    label 744 469 "Index five · signed zoom at radius at least 200" ink 17 ++
    label 744 510 "Extra turns" ink 16 700 ++
    label 958 510 "Side interiors" ink 16 700 ++
    label 1173 510 "Exceptional corners" ink 16 700 ++
    line 744 523 1356 523 rule ++
    label 744 551 "0" ink 19 700 ++ label 958 551 "Absent" ink 19 ++
    label 1173 551 "Absent" ink 19 ++
    label 744 585 "1" ink 19 700 ++ label 958 585 "Present" teal 19 ++
    label 1173 585 "Absent" ink 19 ++
    label 744 619 "2" ink 19 700 ++ label 958 619 "Present" teal 19 ++
    label 1173 619 "Present" teal 19 ++
    rect 744 653 612 76 9 "#edf2f7" ++
    label 765 682 "One singular direction" teal 19 700 ++
    label 765 708 "Opposite relative facets supply either tie choice." ink 17

private def svg (training photo : Snapshot) : String :=
  let sites := rows photo 12
  let desired := targetCrop 12
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' height='776' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>One fivefold orbit and a frozen observer</title>\n" ++
  "<desc id='desc'>A finite orbit crop with missing Penrose vertices, paired with " ++
  "the frozen classifier and the signed depth thresholds at the first parallel boundary.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  "<defs><marker id='arrow' viewBox='0 0 8 8' refX='7' refY='4' markerWidth='6' " ++
  "markerHeight='6' orient='auto'><path d='M 0 0 L 8 4 L 0 8 z' fill='#087c78'/>" ++
  "</marker></defs>\n" ++
  rect 0 0 1400 776 0 "#fff" ++ rect 0 0 700 776 0 navy ++
  field photo sites desired ++ proof training photo sites desired ++ "</svg>\n"

def generate (args : List String) : IO Unit := do
  let #[training, photo] := walk #[67, 84] 17 |
    throw (IO.userError "Expected both training and held-out snapshots")
  let path := "notes/figures/walls/18-golden-transfer.svg"
  let content := svg training photo
  match args with
  | [] => IO.FS.writeFile path content
  | ["--check"] =>
    if (← IO.FS.readFile path) != content then
      throw (IO.userError s!"Generated figure differs from {path}")
  | _ => throw (IO.userError "Use GoldenTransferPlate.lean [--check]")

end GoldenTransferPlate

def main : List String → IO Unit := GoldenTransferPlate.generate

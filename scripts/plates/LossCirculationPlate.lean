/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.LossCirculationData

open TDCSG.Five TDCSG.Five.GoldenTransfer
open TDCSG.Physics.HiddenLocation.Crop (center)
open TDCSG.Physics.LossCirculation.Data

namespace LossCirculationPlate

private def navy := "#091c30"
private def ink := "#142c3c"
private def aqua := "#65dfd7"
private def gold := "#ffd283"
private def ice := "#bcd6e4"
private def teal := "#087c78"
private def violet := "#a9b8fa"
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

private def point (q : Cyc) : Float × Float := Id.run do
  let mut x := 0.0
  let mut y := 0.0
  let coefficients := #[q.c0, q.c1, q.c2, q.c3]
  for j in [:4] do
    let t := 6.283185307179586 * j.toFloat / 5
    x := x + Float.cos t * coefficients[j]!.toFloat
    y := y + Float.sin t * coefficients[j]!.toFloat
  return (350 + 28*x, 414 - 28*y)

private def field (photo : Snapshot) : String := Id.run do
  let centres := rows photo 8
  let ports := hardware photo centres 5
  let raw := photograph photo ports centres
  let rows := physical .none raw
  let witness := (graph .none rows).cells.largest.filterMap fun i ↦ rows[i]?.map Row.centre
  let mut body := label 44 54 "21    /    FROZEN FIVEFOLD HARDWARE" aqua 17 700 ++
    label 44 103 "Two losses on one port bank" "#ffffff" 35 700 ++
    label 44 146 "191 photographed centres at signed depth 67, crop radius 8." ice ++
    line 104 414 596 414 "#28445a" ++ line 350 170 350 657 "#28445a" ++
    circle 350 414 224 "none" "#53768d"
  for r in [false, true] do
    let color := if r then violet else aqua
    let (x, y) := point (center r)
    body := body ++ circle x y (28 * 0.61803398875) "#25485e" color 1.5
    for q in (split ports r).1 do
      let (u, v) := point q
      body := body ++ circle u v 0.95 color "none"
  for q in centres do
    let (x, y) := point q
    if witness.contains q then
      body := body ++ circle x y 5.4 gold navy 1.3
    else
      body := body ++ circle x y 2.45 ice navy 0.65
  return body ++
    label 232 351 "U+" aqua 20 700 ++ label 442 490 "U−" violet 20 700 ++
    circle 51 678 4 ice "none" ++ label 66 684 "Photographed centres" ice 17 ++
    circle 278 678 5.6 gold "none" ++ label 293 684 "Nine rows with the same two lost words" gold 17 ++
    circle 51 720 5 "none" aqua 1.4 ++
    label 66 726 "22 relative offsets per deletion, on 1,391 frozen ports" ice 17

private def proof : String := Id.run do
  let mut body := label 744 54 "PROOF DIAGRAM    /    WEIGHTED VERTEX DELETION" teal 17 700 ++
    label 744 103 "Exact memory dimension" ink 35 700 ++
    label 744 146 "One edge per distinct whole input, joining its two lost words." ink ++
    rect 744 177 612 111 10 "#e9f3f2" ++
    label 765 210 "Upper bound" teal 18 700 ++
    label 887 210 "The first supported vertex bounds encoder rank." ink 18 ++
    line 765 229 1335 229 rule ++
    label 765 259 "Witness" teal 18 700 ++
    label 887 259 "A maximum cell attains that size in every crop." ink 18 ++
    label 745 322 "DEPTH" ink 15 700 ++ label 844 322 "RADIUS" ink 15 700 ++
    label 973 322 "BARE" ink 15 700 "middle" ++ label 1084 322 "+ MARK" ink 15 700 "middle" ++
    label 1196 322 "− MARK" ink 15 700 "middle" ++ label 1315 322 "BOTH" ink 15 700 "middle" ++
    line 744 337 1356 337 rule
  for k in [:crops.size] do
    let y := 367 + 44*k
    let (depth, radius) := crops[k]!
    let caps := referenceOptima[k]!
    let tint := if k ≥ 5 then "#eff6f5" else if k % 2 == 0 then "#f4f7f9" else "#ffffff"
    body := body ++ rect 744 (y - 26) 612 42 3 tint ++
      label 745 y (toString depth) ink 19 700 ++ label 866 y (toString radius) ink 19 400 "middle"
    for j in [:4] do
      let x := #[973, 1084, 1196, 1315][j]!
      body := body ++ label x y (toString caps[j]!) (if j == 0 then teal else ink) 21 700 "middle"
  return body ++ line 744 660 1356 660 rule ++
    label 744 692 "Both routes have disjoint packed images in every test." ink 18 ++
    label 744 722 "In the two late crops the marker adds input labels." ink 18

private def svg (photo : Snapshot) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' height='776' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Exact memory for two reflected loss routes</title>\n" ++
  "<desc id='desc'>The depth-67 fivefold crop, its two relative loss masks and its nine-row " ++
  "code, beside exact hidden and flagged memory dimensions for seven crops.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1400 776 0 "#ffffff" ++ rect 0 0 700 776 0 navy ++ field photo ++ proof ++ "</svg>\n"

end LossCirculationPlate

def main (args : List String) : IO Unit := do
  let path := "notes/figures/physics/21-loss-circulation.svg"
  let some photo := (walk #[67] 13)[0]? | throw (IO.userError "Missing training snapshot")
  let plate := LossCirculationPlate.svg photo
  match args with
  | [] => IO.FS.writeFile path plate
  | ["--check"] =>
    if (← IO.FS.readFile path) != plate then
      throw (IO.userError "Plate 21 differs")
    IO.println "Plate 21 matches."
  | _ => throw (IO.userError "Expected no arguments or --check")

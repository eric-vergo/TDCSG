/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.HiddenLocationCrop

open TDCSG.Five TDCSG.Physics.HiddenLocation.Crop

namespace HiddenLocationPlate

private def navy := "#091c30"
private def ink := "#142c3c"
private def aqua := "#65dfd7"
private def gold := "#ffd283"
private def ice := "#bcd6e4"
private def teal := "#087c78"
private def violet := "#a9b8fa"
private def rust := "#f4a391"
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

/-- Plot the physical plane in the normalized `q` chart. -/
private def point (q : Cyc) : Float × Float := Id.run do
  let mut x := 0.0
  let mut y := 0.0
  let cs := #[q.c0, q.c1, q.c2, q.c3]
  for j in [:4] do
    let t := 6.283185307179586 * j.toFloat / 5
    x := x + Float.cos t * cs[j]!.toFloat
    y := y + Float.sin t * cs[j]!.toFloat
  return (350 + 68*x, 410 - 68*y)

private def field : String := Id.run do
  let all := patterns true
  let sites := hardware all
  let mut body := label 44 54 "19    /    FIVEFOLD OCCUPATION" aqua 17 700 ++
    label 44 103 "Two reflected loss disks" "#ffffff" 34 700 ++
    label 44 146 "The selected disk deletes 17 bits and leaves ordered ports." ice 19 ++
    line 117 410 583 410 "#28445a" ++ line 350 177 350 643 "#28445a" ++
    circle 350 410 204 "none" "#53768d"
  for s in [false, true] do
    let color := if s then violet else aqua
    let (x, y) := point (center s)
    body := body ++ circle x y (68 * 0.61803398875) "#18374d" color 1.9
    for q in sites.filter (erased s) do
      let (u, v) := point q
      body := body ++ circle u v 2.45 "none" color 0.85
    body := body ++ circle x y 3.4 color "none"
  for (q, _) in all do
    let (x, y) := point q
    if contacts.contains q then
      body := body ++ circle x y 6.2 "none" rust 2.3
    else if triple.contains q then
      body := body ++ circle x y 6.2 gold navy 1.3
    else
      body := body ++ circle x y 3.3 ice navy 0.8
  return body ++ label 130 252 "U+" aqua 21 700 ++ label 560 569 "U−" violet 21 700 ++
    label 449 235 "Crop radius 3" ice 17 ++
    circle 52 675 4 ice "none" ++ label 67 681 "45 original centres" ice 17 ++
    circle 250 675 5.9 "none" rust 2 ++ label 265 681 "2 restored centres" rust 17 ++
    circle 475 675 6 gold "none" ++ label 490 681 "Common 3-row code" gold 17 ++
    circle 52 717 3.2 "none" aqua 1.2 ++
    label 67 723 "Erased hardware offsets, shown in the same q coordinates" ice 17

private def proof : String :=
  label 744 54 "PROOF DIAGRAM    /    RECOVERY CHANNELS" teal 17 700 ++
  label 744 103 "What the ports preserve" ink 34 700 ++
  label 744 146 "Each occupied packed word identifies its route and row jointly." ink 19 ++
  rect 744 182 134 86 10 "#edf2f7" ++
  label 811 219 "Row x" ink 21 700 "middle" ++
  label 811 245 "occupation" ink 16 400 "middle" ++
  arrow 879 208 926 208 ++ arrow 879 243 926 243 ++
  label 947 214 "Route +" teal 18 700 ++ label 947 249 "Route −" "#455da9" 18 700 ++
  arrow 1025 208 1063 208 ++ arrow 1025 243 1063 243 ++
  rect 1070 182 286 86 10 "#e5f3f2" ++
  label 1213 218 "Packed word R(s,x)" teal 21 700 "middle" ++
  label 1213 245 "Same receiver ports" ink 16 400 "middle" ++
  line 744 302 1356 302 rule ++
  label 744 335 "Available information" ink 17 700 ++
  label 1207 335 "Exact dim." ink 17 700 "middle" ++
  label 1331 335 "Error¹" ink 17 700 "middle" ++
  label 744 377 "Hidden or classical route" ink 20 700 ++
  label 1207 377 "3" teal 22 700 "middle" ++ label 1331 377 "½" ink 22 700 "middle" ++
  label 744 404 "The coherent lookup restores the classical route." ink 17 ++
  line 744 424 1356 424 rule ++
  label 744 458 "Coherent route, lexicographic loss" ink 20 700 ++
  label 1207 458 "3" teal 22 700 "middle" ++ label 1331 458 "¼" ink 22 700 "middle" ++
  label 744 485 "Reflection alignment attains the best exact dimension, six." ink 17 ++
  line 744 505 1356 505 rule ++
  label 744 539 "Measured phase announcement" ink 20 700 ++
  label 1207 539 "1" "#a34a2f" 22 700 "middle" ++ label 1331 539 "½" ink 22 700 "middle" ++
  label 744 566 "A copy in the environment distinguishes every row." ink 17 ++
  line 744 586 1356 586 rule ++
  label 744 616 "¹ Best half diamond error on the same two-row test." ink 17 ++
  rect 744 652 612 80 9 "#edf2f7" ++
  label 766 686 "Held-out closure" teal 21 700 ++
  label 766 714 "Predicting the two restored sites recovers the same three-row code." ink 17

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' height='776' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Two reflected fivefold loss disks</title>\n" ++
  "<desc id='desc'>Fivefold crop centres and erased offsets, paired with a comparison of " ++
  "flagged, hidden, and coherent location recovery and phase announcement.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  "<defs><marker id='arrow' viewBox='0 0 8 8' refX='7' refY='4' markerWidth='6' " ++
  "markerHeight='6' orient='auto'><path d='M 0 0 L 8 4 L 0 8 z' fill='#087c78'/>" ++
  "</marker></defs>\n" ++
  rect 0 0 1400 776 0 "#fff" ++ rect 0 0 700 776 0 navy ++ field ++ proof ++ "</svg>\n"

end HiddenLocationPlate

def main (args : List String) : IO Unit := do
  let path := "notes/figures/physics/19-hidden-location.svg"
  match args with
  | [] => IO.FS.writeFile path HiddenLocationPlate.svg
  | ["--check"] =>
    if (← IO.FS.readFile path) != HiddenLocationPlate.svg then
      throw (IO.userError "plate 19 differs")
    IO.println "Plate 19 matches."
  | _ => throw (IO.userError "expected no arguments or --check")

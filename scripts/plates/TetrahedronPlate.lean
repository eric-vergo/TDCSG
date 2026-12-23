/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std

namespace TetrahedronPlate

private def navy := "#091c30"
private def ink := "#142c3c"
private def aqua := "#65dfd7"
private def gold := "#ffd283"
private def ice := "#bcd6e4"
private def teal := "#087c78"
private def violet := "#5d50a9"
private def rust := "#b85326"

private def text (x y : Nat) (body color : String) (size : Nat := 19)
    (weight : Nat := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' font-size='{size}' fill='{color}' text-anchor='{anchor}' " ++
    s!"font-weight='{weight}'>{body}</text>\n"

private def box (x y w h : Nat) (fill : String) (round : Nat := 0) : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{round}' fill='{fill}'/>\n"

private def edge (x y u v : Nat) (color : String) (width : Nat := 2) : String :=
  s!"<path d='M{x} {y} L{u} {v}' stroke='{color}' stroke-width='{width}'/>\n"

private def table (x : Nat) (klein : Bool) : String := Id.run do
  let title := if klein then "Klein four" else "Cyclic four"
  let mut body := text (x+116) 206 title "#ffffff" 23 700 "middle"
  let palette := #[aqua, gold, "#b7b8ff", "#f39a89"]
  for i in [:4] do
    body := body ++ text (x + 29 + i*58) 246 (toString i) ice 17 500 "middle" ++
      text (x-20) (289+i*58) (toString i) ice 17 500 "middle"
    for j in [:4] do
      let d := if klein then i ^^^ j else (j + 4 - i) % 4
      body := body ++ box (x+58*j+2) (256+58*i) 54 54 palette[d]! 6 ++
        text (x+58*j+29) (291+58*i) (toString d) navy 25 700 "middle"
  body := body ++ s!"<rect x='{x-3}' y='251' width='122' height='122' rx='10' " ++
    "stroke='#fff' stroke-width='3' fill='none'/>\n"
  let legend := if klein then "1 = 1" else "1 ≠ 3"
  let count := if klein then "12 rectangles" else "4 rectangles"
  return body ++ text (x+116) 531 legend "#ffffff" 25 700 "middle" ++
    text (x+116) 576 count gold 22 700 "middle"

private def field : String :=
  text 44 54 "20    /    GROUP TABLES" aqua 17 700 ++
  text 44 103 "Same spectra, different rectangles" "#fff" 34 700 ++
  text 44 145 "Each square shows the column minus the row in its group." ice ++
  table 77 false ++ table 388 true ++
  edge 44 613 656 613 "#2c465c" ++
  text 44 651 "Look at the four outlined cells." aqua 21 700 ++
  text 44 687 "A rectangle counts when both diagonals match in colour." ice ++
  text 44 719 "The totals use all pairs of distinct rows and columns." ice

private def vertex (x y : Nat) (name : String) : String :=
  s!"<circle cx='{x}' cy='{y}' r='22' fill='{ink}'/>\n" ++
  text x (y+7) name "#fff" 22 700 "middle"

private def proof : String :=
  text 744 54 "PROOF DIAGRAM    /    FOUR SHARED INDICES" teal 17 700 ++
  text 744 103 "A six-edge test" ink 34 700 ++
  text 744 145 "Each vertex supplies one state to three matrix entries." ink ++
  edge 786 225 1010 225 teal 5 ++ edge 786 411 1010 411 teal 5 ++
  edge 786 225 786 411 violet 5 ++ edge 1010 225 1010 411 violet 5 ++
  edge 786 225 1010 411 rust 5 ++ edge 786 411 1010 225 "#fff" 14 ++
  edge 786 411 1010 225 rust 5 ++
  vertex 786 225 "x" ++ vertex 1010 225 "y" ++
  vertex 786 411 "z" ++ vertex 1010 411 "w" ++
  text 1080 220 "Equal labels" ink 21 700 ++
  edge 1080 262 1125 262 teal 5 ++ text 1141 269 "Row" teal 21 700 ++
  edge 1080 315 1125 315 violet 5 ++ text 1141 322 "Column" violet 21 700 ++
  edge 1080 368 1125 368 rust 5 ++ text 1141 375 "Difference" rust 21 700 ++
  text 744 480 "Include coincidences and all four orders of each rectangle." ink 18 ++
  edge 744 504 1356 504 "#c7d9df" ++
  text 744 541 "Ordered cell assignments" ink 19 700 ++
  text 1190 541 "Cyclic" ink 18 700 "middle" ++
  text 1310 541 "Klein" ink 18 700 "middle" ++
  text 744 578 "16 constant + 4 per rectangle" ink ++
  text 1190 578 "32" ink 20 700 "middle" ++ text 1310 578 "64" ink 20 700 "middle" ++
  box 734 598 632 56 "#e5f3f2" 8 ++
  text 744 634 "Normalized count  /  16" teal 21 700 ++
  text 1190 635 "2" teal 26 700 "middle" ++ text 1310 635 "4" teal 26 700 "middle" ++
  text 744 697 "The result survives uniform replication of the cells." ink 18 ++
  text 744 726 "Every graph with fewer than six edges gives a tie." ink 18

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' height='776' " ++
    "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
    "<title id='title'>A tetrahedral correlation separates two group tables</title>\n" ++
    "<desc id='desc'>The cyclic table has four matching rectangles and the Klein table " ++
    "has twelve. After including coincident corners the six-edge test gives two and four." ++
    "</desc>\n<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra -->\n" ++
    box 0 0 1400 776 "#fff" ++ box 0 0 700 776 navy ++ field ++ proof ++ "</svg>\n"

end TetrahedronPlate

def main (args : List String) : IO Unit := do
  let path := "notes/figures/physics/20-tetrahedron.svg"
  match args with
  | [] => IO.FS.writeFile path TetrahedronPlate.svg
  | ["--check"] =>
    unless (← IO.FS.readFile path) == TetrahedronPlate.svg do
      throw (IO.userError "plate 20 differs")
    IO.println "Plate 20 matches."
  | _ => throw (IO.userError "expected no arguments or --check")

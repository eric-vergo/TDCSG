/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Box
import TDCSGFigures.Films.Style

/-!
# The window and the five counters side by side

Both films of the chapter "Boxed in" show the window at the left and the five counters at the right.
The window is turned so that the arrow of the third counter `n₂` points up: a step that raises this
counter goes straight up in the window. Each counter is a row of floors, one above the other, with a
dot on the floor on which the counter is. The heights of the floors are a choice of the drawing; the
window and all its centers are exact.

A wall is a thick line on its floor `m`, with a pale band up to the floor `m + 1`. The band stands
for the stairs up from the floor `m`, which are the ones that end in a dead end.

## Main definitions

* `boxedFrame`: the frame of both films.
* `Rows`: where the five rows stand, with `Rows.at_`, `Rows.shelves`, `Rows.wall`.
* `turnedUp`, `arrowUp`: the places of the centers and the arrows in the turned window.
* `centerWalk`: the walker and the dots go along a walk.
-/

namespace TDCSGFigures.Films.Boxed

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Films.Box

/-- The frame of both films: from `-1.11` to `2.5` and from `-1.98` to `1.14`. -/
def boxedFrame : Scene.Frame :=
  { center := (139 / 200, -42 / 100), height := 312 / 100, aspect := 361 / 312 }

/-! ### The turned window -/

/-- The point `p` after a quarter turn about `0`. -/
def quarter (p : Pt) : Pt := (-p.2, p.1)

/-- The place of the center of the label `n` in the window about `0`, for the window center `x`,
turned so that the arrow `ζ²` points up. -/
def turnedUp (x : Rat) (n : Label) : Pt :=
  let q : Int := x.den
  quarter (place ⟨(Zeta5.ofInt q * proj n - Zeta5.ofInt x.num) * zeta 3, x.den⟩)

/-- The arrow of the counter `j` in the turned window. -/
def arrowUp (j : Nat) : Pt := quarter (arrow5 (j + 3))

/-- A center with the mark of its kind, `d` points wide. -/
def centerDot (x : Rat) (d : Rat) (n : Label) : Elem Num :=
  if weight n == 0 then marker (turnedUp x n) .circle d (ink leftRole)
  else marker (turnedUp x n) .rect d (ink rightRole)

/-! ### The rows -/

/-- The number `m` as a formula. -/
def floorNumber (m : Int) : String := s!"${m}$"

/-- Where the five rows stand. -/
structure Rows where
  /-- The height of the floor `0`. -/
  zero : Rat
  /-- The height of a floor. -/
  rise : Rat

/-- The horizontal place of the row of the counter `j`. -/
def rowX (j : Nat) : Rat := 146 / 100 + 23 * j / 100

/-- Half the width of a floor. -/
def rowHalf : Rat := 9 / 100

/-- The height of the floor `m`. -/
def Rows.height (s : Rows) (m : Rat) : Rat := s.zero + m * s.rise

/-- The place of the floor `m` of the counter `j`. -/
def Rows.at_ (s : Rows) (j : Nat) (m : Int) : Pt := spot (rowX j) (s.height m)

/-- The floors from `lo` to `hi` of the counter `j`. -/
def Rows.shelves (s : Rows) (j : Nat) (lo hi : Int) : Elem Num :=
  scope <| (intsFrom lo (hi - lo + 1).toNat).map fun (m : Int) =>
    segment (.pt (spot (rowX j - rowHalf) (s.height m)))
        (.pt (spot (rowX j + rowHalf) (s.height m)))
      |>.faint |>.width (6 / 5)

/-- The wall at the floor `m` of the counter `j`: a thick line, and a band for the stairs up from it. -/
def Rows.wall (s : Rows) (j : Nat) (m : Int) : Elem Num :=
  let a := rowX j - rowHalf
  let b := rowX j + rowHalf
  let y := s.height m
  let y' := s.height (m + 1)
  scope
    [ region (polygon [.pt (spot a y), .pt (spot b y), .pt (spot b y'), .pt (spot a y')])
        (ink goodRole) (3 / 10),
      segment (.pt (spot a y)) (.pt (spot b y)) |>.stroke (ink goodRole) |>.width 4 ]

/-- The names of the counters at the height `y`. -/
def rowNames (y : Rat) : List (Elem Num) :=
  (List.range 5).map fun j => tag (spot (rowX j) y) s!"$n_{j}$"

/-- The arrow of the counter `j` in the turned window, small, about the height `y` in its row. -/
def rowArrow (y : Rat) (j : Nat) : Elem Num :=
  let v := vsmul (num (7 / 100)) (arrowUp j)
  let c := spot (rowX j) y
  arrow (.pt (vsub c v)) (.pt (vadd c v)) |>.width (6 / 5)

/-- The dot of a counter. -/
def rowDot (p : Pt) : Elem Num := marker p .circle 9 (ink focusRole)

/-- A floor that a counter takes on some center. -/
def takenDot (p : Pt) : Elem Num := marker p .circle 7 .ink

/-! ### Walks -/

/-- The walker goes from the center `n` to the center `m`, and the dot of the counter that the step
changes goes to its new floor. -/
def centerStep (s : Rows) (x : Rat) (n m : Label) : List (Clip Num) :=
  slide "walker" (vsub (turnedUp x m) (turnedUp x n)) ::
    match counterMove n m with
    | some (j, _) =>
      [slide s!"dot{j}" (vsub (s.at_ j (m.getD j 0)) (s.at_ j (n.getD j 0)))]
    | none => []

/-- The steps of the walk with the numbers from `k` on, one after the other: the step number `i` takes
the time `d i` and draws the line `stepi`. -/
def centerWalk (s : Rows) (x : Rat) (walk : List Label) (k count : Nat) (d : Nat → Rat) :
    List (Clip Num) :=
  (((walk.zip walk.tail).zipIdx.drop k).take count).map fun ((n, m), i) =>
    allIn (d i) (create s!"step{i}" :: centerStep s x n m)

/-- The lines of a walk, the objects `step0`, `step1`, …. -/
def walkLines (x : Rat) (walk : List Label) : List (Elem Num) :=
  (walk.zip walk.tail).zipIdx.map fun ((n, m), i) =>
    segment (.pt (turnedUp x n)) (.pt (turnedUp x m)) |>.stroke (ink focusRole) |>.width (11 / 5)
      |>.named s!"step{i}"

end TDCSGFigures.Films.Boxed

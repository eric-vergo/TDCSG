/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Boxed.Rows

/-!
# The film "The box"

The point `z = 0`, whose window center is `x = 1/2`, at two radii below the critical one.

At `r = 2.1317` a walk of 265 steps is drawn as a line: to the right the number of the step, upward
the floor of the counter `n₂`. It touches the wall `-28` and the wall `27`, and one more step takes it
back. Two insets show the two places enlarged.

At `r = 1.95` the walls are near. Five rows show the five counters between their walls, and the window
shows the 18 centers that can be reached.

## Main definitions

* `theBox`: the film.
-/

namespace TDCSGFigures.Films.Boxed

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Films.Box

namespace TheBox

/-! ### The long walk as a line -/

/-- The place in the graph for the step number `k` and the floor `m`. -/
def graphAt (k : Nat) (m : Rat) : Pt :=
  spot (-70 / 100 + 115 * k / 10000) (-41 / 100 + 43 * m / 1000)

/-- The floors of the counter `n₂` along the walk, with the step back from the dead end at the wall
above. -/
def floors : List Int := boxFloors ++ [boxFloors.getD (boxFloors.length - 2) 0]

/-- The place in the graph of the walk after `k` steps. -/
def walkAt (k : Nat) : Pt := graphAt k (floors.getD k 0)

/-- The part of the walk from the step `k` to the step `k'`, as a line. -/
def leg (k k' : Nat) : Elem Num :=
  polyline (((List.range (k' + 1)).drop k).map fun i => .pt (walkAt i))
    |>.stroke (ink focusRole) |>.width (11 / 5)

/-- The step at which the walk touches the wall below. -/
def lowStep : Nat := 88

/-- The step at which the walk touches the wall above. -/
def highStep : Nat := 265

/-- The line `leg` of the steps from `k` to `k'` is drawn, and the mark goes with it. The mark goes
straight from the first place to the last, less than two floors from the line at each time. -/
def ride (leg : String) (k k' : Nat) : List (Clip Num) :=
  [create leg, slide "climber" (vsub (walkAt k') (walkAt k))]

/-- The left and the right end of the lines of the floors. -/
def graphEnds : Rat × Rat := (-70 / 100, 246 / 100)

/-- The wall at the floor `m`: its line, and the band of the stairs up from it. -/
def longWall (m : Int) : Elem Num :=
  let (a, b) := graphEnds
  let y := (graphAt 0 m).2
  let y' := (graphAt 0 (m + 1)).2
  scope
    [ region (polygon [.pt (num a, y), .pt (num b, y), .pt (num b, y'), .pt (num a, y')])
        (ink goodRole) (3 / 10),
      segment (.pt (num a, y)) (.pt (num b, y)) |>.stroke (ink goodRole) |>.width (5 / 2) ]

/-- The number of a floor at the left of the graph. -/
def graphNumber (m : Int) (i : Ink := .ink) : Elem Num :=
  tag (vsub (graphAt 0 m) (spot (14 / 100) 0)) (floorNumber m) .east i

/-- The inset about the place of the walk after `k` steps, in the box from `lo` to `hi`. -/
def touchView (name : String) (k : Nat) (lo hi : Rat × Rat) : Inset :=
  closeUp boxedFrame name (nearPoint (walkAt k)) (20 / 100) lo hi

/-- The names of the objects of the first half of the film. -/
def graphNames : List String :=
  ["graphRadius", "graphWord", "startLine", "zero", "stepsWord", "lowWall", "lowNumber", "lowWord",
    "highWall", "highNumber", "highWord", "legDown", "legUp", "legLast", "legBack", "climber"]

/-! ### The five counters -/

/-- The window center `1/2`. -/
def boxX : Rat := 1 / 2

/-- The smaller radius. -/
def smallRadius : Rat := 39 / 20

/-- The rows, with floors from `-7` to `11`. -/
def rows : Rows := { zero := -674 / 1000, rise := 134 / 1000 }

/-- The walls of the counter `j`. -/
def wallsOf (j : Nat) : Int × Int := (componentRows.getD j ((0, 0), (0, 0))).2

/-- The floors that a walk can take between the walls of the counter `j`: from the lower wall to one
floor above the upper one. -/
def openFloors (j : Nat) : Int × Int := ((wallsOf j).1, (wallsOf j).2 + 1)

/-- The number of the floors that a walk can take. -/
def choices (j : Nat) : Nat := ((openFloors j).2 - (openFloors j).1 + 1).toNat

/-- The 18 centers. -/
def centers : List Label := ((integerLayers 1521 400 1 2 64).getD []).flatten

/-- The steps between the centers. -/
def links : List (Label × Label) :=
  centers.flatMap fun n => (centers.filter fun m => weight n == 0 && (counterMove n m).isSome).map (n, ·)

/-- The row of the counter `j`: its floors, its two walls and their numbers. -/
def rowOf (j : Nat) : Elem Num :=
  let (lo, hi) := wallsOf j
  scope
    [ rows.shelves j lo (hi + 1), rows.wall j lo, rows.wall j hi,
      tag (vsub (rows.at_ j lo) (spot 0 (5 / 100))) (floorNumber lo) .north (ink goodRole),
      tag (vadd (rows.at_ j (hi + 1)) (spot 0 (5 / 100))) (floorNumber hi) .south (ink goodRole) ]

/-- The line through the floors that the label `n` has in the five rows. -/
def chain (n : Label) : Elem Num :=
  polyline ((List.range 5).map fun j => .pt (rows.at_ j (n.getD j 0)))

/-- A walk of five steps, each of which changes another counter. -/
def shortWalk : List Label := walkFrom zeroLabel [4, 3, 2, 1, 0]

/-- The label at the end of `shortWalk`. -/
def picked : Label := shortWalk.getLast?.getD zeroLabel

/-- Three centers whose lines are shown one after the other. -/
def shown : List Label := [3, 11, 17].map (centers.getD · zeroLabel)

/-- A label as a formula. -/
def labelWord (n : Label) : String :=
  "$(" ++ String.intercalate ",\\," (n.toList.map toString) ++ ")$"

/-- The number of choices as a product. -/
def product : String := "$" ++ String.intercalate " \\cdot " ((List.range 5).map (toString <| choices ·)) ++ "$"

/-- The value of the product. -/
def allChoices : Nat := ((List.range 5).map choices).foldl (· * ·) 1

/-- A number with a thin space before its last three digits. -/
def grouped (n : Nat) : String :=
  let digits := toString (n % 1000)
  s!"{n / 1000}\\," ++ String.ofList (List.replicate (3 - digits.length) '0') ++ digits

/-! ### The film -/

/-- The objects of the first half. -/
def graphStage : List (Elem Num) :=
  let (a, b) := graphEnds
  let right := num b
  [ tag (spot (-107 / 100) (105 / 100)) "$r = 2.1317$" .west |>.named "graphRadius",
    tag (spot (-20 / 100) (105 / 100)) "counter $n_2$" .west |>.named "graphWord",
    segment (.pt (num a, (graphAt 0 0).2)) (.pt (right, (graphAt 0 0).2)) |>.faint |>.width (6 / 5)
      |>.named "startLine",
    graphNumber 0 |>.named "zero",
    tag (vsub (right, (graphAt 0 0).2) (spot 0 (5 / 100))) "steps" .northEast (ink quietRole)
      |>.named "stepsWord",
    longWall (-28) |>.named "lowWall",
    graphNumber (-28) (ink goodRole) |>.named "lowNumber",
    tag (vsub (right, (graphAt 0 (-28)).2) (spot 0 (5 / 100))) "wall below" .northEast
      (ink goodRole) |>.named "lowWord",
    longWall 27 |>.named "highWall",
    graphNumber 27 (ink goodRole) |>.named "highNumber",
    tag (vadd (right, (graphAt 0 28).2) (spot (-45 / 100) (5 / 100))) "wall above" .southEast (ink goodRole)
      |>.named "highWord",
    leg 0 lowStep |>.named "legDown", leg lowStep (highStep - 1) |>.named "legUp",
    leg (highStep - 1) highStep |>.named "legLast",
    leg highStep (highStep + 1) |>.named "legBack",
    point (walkAt 0) |>.named "climber" ]

/-- The objects of the second half. -/
def rowStage : List (Elem Num) :=
  [ windowCircle middle (num (smallRadius / 2)) |>.named "window",
    tag (spot (-107 / 100) (105 / 100)) "$r = 1.95$" .west |>.named "radius",
    scope (links.map fun (n, m) =>
      segment (.pt (turnedUp boxX n)) (.pt (turnedUp boxX m)) |>.faint |>.width (6 / 5))
      |>.named "links" ] ++
  walkLines boxX shortWalk ++
  [ scope (centers.map (centerDot boxX 8)) |>.named "centers" ] ++
  (List.range 5).map (fun j => rowOf j |>.named s!"row{j}") ++
  (List.range 5).map (fun j => tag (spot (rowX j) (111 / 100)) s!"$n_{j}$" .north
    |>.named s!"name{j}") ++
  [ scope ((List.range 5).map (rowArrow (-189 / 100))) |>.named "arrows",
    scope (centers.map fun n => chain n |>.width (6 / 5) |>.stroke (ink quietRole)) |>.named "chains",
    chain picked |>.stroke (ink focusRole) |>.width (11 / 5) |>.named "chain" ] ++
  shown.zipIdx.map (fun (n, i) =>
    scope [ region (marker (turnedUp boxX n) .circle 19 (ink focusRole)) (ink focusRole) (2 / 5),
      centerDot boxX 8 n, chain n |>.stroke (ink focusRole) |>.width (11 / 5) ]
      |>.named s!"shown{i}") ++
  [ scope ((List.range 5).flatMap fun j => [-1, 0, 1].filterMap fun (m : Int) =>
      if centers.any (·.getD j 0 == m) then some (takenDot (rows.at_ j m)) else none)
      |>.named "taken" ] ++
  (List.range 5).map (fun j => rowDot (rows.at_ j 0) |>.named s!"dot{j}") ++
  [ point (turnedUp boxX zeroLabel) |>.named "walker",
    tag (spot 0 (-125 / 100)) (labelWord picked) |>.named "label",
    tag (spot 0 (-125 / 100)) "18 centers" |>.named "eighteen",
    tag (spot 0 (-152 / 100)) product |>.named "product",
    tag (spot 0 (-172 / 100)) ("$= " ++ grouped allChoices ++ "$ choices") |>.named "value" ]

/-- **The box.** -/
def theBox : Scene Num := withPoster (name := "choice")
  { title := "The box"
    description := "First a graph: the floor of one counter during a walk of 265 steps. The line goes \
      down to a wall at floor -28, turns, goes up to a wall at floor 27 and turns again. Then, for \
      smaller disks, a window with 18 centers and beside it five rows of floors, each between two \
      walls. One dot in every row, joined by a line, makes the label of a center."
    width := filmWidth
    frame := boxedFrame
    stage := graphStage ++ rowStage
    insets :=
      [ touchView "lowView" lowStep (70 / 100, 14 / 100) (99 / 100, 44 / 100),
        touchView "highView" highStep (22 / 100, 53 / 100) (51 / 100, 83 / 100) ]
    play :=
      [ beat "between" "One counter of a walk that starts on floor 0. There is a wall below it and a \
            wall above it."
          [ allIn showTime [fadeIn "stepsWord", fadeIn "graphWord"],
            allIn 1 [create "lowWall", fadeIn "lowNumber", fadeIn "lowWord"],
            allIn 1 [create "highWall", fadeIn "highNumber", fadeIn "highWord"] ],
        beat "below" "After 88 steps the walk touches the wall below. There it is in a dead end."
          [ (allIn 4 (ride "legDown" 0 lowStep)).rate .linear,
            fadeIn "lowView" |>.during showTime ],
        beat "above" "It has to turn back. Much later it touches the wall above, in a dead end again."
          [ fadeOut "lowView" |>.during showTime,
            (allIn 7 (ride "legUp" lowStep (highStep - 1))).rate .linear,
            allIn (3 / 5) (ride "legLast" (highStep - 1) highStep),
            fadeIn "highView" |>.during showTime ],
        beat "neither" "If a walk starts between two walls and its first step does not cross one, \
            it can touch both but pass neither."
          [ allIn moveTime (ride "legBack" highStep (highStep + 1)) ],
        beat "smaller" "The same point with smaller disks. The walls of this counter are closer now."
          [ allIn showTime (fadeOut "highView" :: graphNames.map fadeOut),
            allIn showTime [fadeIn "window", fadeIn "radius"],
            allIn showTime [fadeIn "row2", fadeIn "name2"],
            allIn showTime [fadeIn "walker", fadeIn "dot2"] ],
        beat "five" "Do this for all five counters."
          [ lagged (1 / 2) ([0, 1, 3, 4].map fun j =>
              allIn showTime [fadeIn s!"row{j}", fadeIn s!"name{j}", fadeIn s!"dot{j}"]) ],
        beat "choice" "Each center is one choice in every row."
          ([ fadeIn "arrows" |>.during showTime ] ++
            centerWalk rows boxX shortWalk 0 5 (fun _ => 4 / 5) ++
            [ create "chain", fadeIn "label" ]),
        beat "all" "From this point a walk can reach 18 centers. Each of them is one such line \
            through the rows."
          [ allIn showTime (["walker", "chain", "label"].map fadeOut ++
              (List.range 5).flatMap fun i => [fadeOut s!"dot{i}", fadeOut s!"step{i}"]),
            allIn 1 [fadeIn "links", fadeIn "centers", fadeIn "eighteen"],
            allIn showTime [fadeIn "shown0", fadeIn "taken"], wait (3 / 5),
            together [vanish "shown0", appear "shown1"], wait (6 / 5),
            together [vanish "shown1", appear "shown2"], wait (6 / 5),
            allIn 1 [fadeOut "shown2", fadeIn "chains"] ],
        beat "finite" "However a walk goes, its counters stay in these rows. There are many choices, \
            but finitely many."
          [ fadeIn "product" |>.during showTime, fadeIn "value" |>.during showTime ] ] }

end TheBox

end TDCSGFigures.Films.Boxed

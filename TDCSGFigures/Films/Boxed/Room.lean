/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Boxed.Rows

/-!
# The film "Running out of room"

The long walk of `TDCSGFigures.Data.RunningExamples`, at `r = 2.13` and the window center `x = 1/5`:
first one walk of 14 steps to a dead end at a wall, then all centers that a walk can reach, layer by
layer, and the walls of the five counters.

## Main definitions

* `runningOutOfRoom`: the film.
-/

namespace TDCSGFigures.Films.Boxed

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Films.Box

namespace Room

/-- The rows of the film, with the floors `-6` to `6`. -/
def rows : Rows := { zero := -2 / 5, rise := 17 / 100 }

/-- The layers of the search from the center `0`: the centers that a walk reaches first after
`0, 1, 2, …` steps. -/
def reached : List (List Label) := (integerLayers 45369 10000 1 5 64).getD []

/-- The steps that lead from one layer to the next. -/
def joining (before layer : List Label) : List (Label × Label) :=
  layer.flatMap fun m => (before.filter fun n => (counterMove n m).isSome).map (·, m)

/-- The floors that the layers reach, as counter and floor, each at the first layer that has it. -/
def newFloors : List (List (Nat × Int)) :=
  (reached.foldl (fun (seen, out) layer =>
    let here := (layer.flatMap fun n => (List.range 5).map fun j => (j, n.getD j 0)).eraseDups
    let new := here.filter fun p => !seen.contains p
    (seen ++ new, out ++ [new])) (([], []) : List (Nat × Int) × List (List (Nat × Int)))).2

/-- The steps that lead to the layer number `k`. -/
def layerLines (k : Nat) : Elem Num :=
  let layer := reached.getD k []
  let before := if k == 0 then [] else reached.getD (k - 1) []
  let lines := (joining before layer).map fun (n, m) =>
    segment (.pt (turnedUp longX n)) (.pt (turnedUp longX m)) |>.faint |>.width (4 / 5)
  scope lines |>.named s!"lines{k}"

/-- The centers of the layer number `k`, over all lines, and the floors that it is the first to take. -/
def layerMarks (k : Nat) : List (Elem Num) :=
  [ scope ((reached.getD k []).map (centerDot longX 6)) |>.named s!"centers{k}",
    scope ((newFloors.getD k []).map fun (j, m) => takenDot (rows.at_ j m)) |>.named s!"floors{k}" ]

/-- The number of the layers. -/
def layerCount : Nat := 24

/-- The number of the centers that a walk of at most `k` steps reaches. -/
def reachedBy (k : Nat) : Nat := ((reached.take (k + 1)).map List.length).sum

/-- The lines of words under the window: the steps of the walk (`walked0`, …), and for all walks at
once the steps (`steps0`, …) and the centers (`found0`, …). Each number has an object, which takes the
place of the one before it. -/
def tallies : List (Elem Num) :=
  let steps := fun (k : Nat) => tag (spot (-12 / 100) (-166 / 100)) s!"steps: {k}" .west
  (List.range 16).map (fun k => steps k |>.named s!"walked{k}") ++
  (List.range 25).map (fun k => steps k |>.named s!"steps{k}") ++
  (List.range layerCount).map fun k =>
    tag (spot (-12 / 100) (-183 / 100)) s!"centers: {reachedBy k}" .west |>.named s!"found{k}"

/-- The object `name` with the number `k` takes the place of the one before it. -/
def nextNumber (name : String) (k : Nat) : Clip Num :=
  together (appear s!"{name}{k}" :: if k == 0 then [] else [vanish s!"{name}{k - 1}"])

/-- The layer number `k` comes in, and then its numbers. -/
def layerIn (k : Nat) : Clip Num :=
  seq
    [ allIn (if k < 4 then 7 / 10 else 2 / 5)
        ([fadeIn s!"centers{k}", fadeIn s!"floors{k}"] ++
          if k == 0 then [] else [fadeIn s!"lines{k}"]),
      nextNumber "steps" k, nextNumber "found" k ]

/-! ### The steps that fail -/

/-- The labels at the other ends of the steps from `n` that leave the window. -/
def leaving (n : Label) : List Label :=
  ((List.range 5).map (step n)).filter fun m => !windowTest 45369 10000 1 5 m

/-- Whether the point is in the left part of the picture, beside the rows. -/
def isBeside (p : Pt) : Bool :=
  klt (num (-107 / 100)) p.1 && klt p.1 (num (115 / 100)) && klt (num (-193 / 100)) p.2 &&
    klt p.2 (num (108 / 100))

/-- A step from `n` that leaves the window: a dashed line with an open ring at its end. A step whose
end is not beside the rows is cut off and has no ring. -/
def failing (n m : Label) : Elem Num :=
  let a := turnedUp longX n
  let b := turnedUp longX m
  if isBeside b then scope [stepLine a b false, openEnd b]
  else
    let part := ([3 / 4, 1 / 2, 1 / 4].find? fun (t : Rat) =>
      isBeside (vadd a (vsmul (num t) (vsub b a)))).getD (1 / 8)
    stepLine a (vadd a (vsmul (num part) (vsub b a))) false

/-- The center before the leaf. -/
def beforeLeaf : Label := #[0, 3, -4, 4, -2]

/-! ### The walls -/

/-- The two steps at a wall: from the leaf up to the floor `-4`, and its mirror image. -/
def wallSteps : List (Label × Label) :=
  [(longLeaf, beforeLeaf), (#[0, -2, 4, -5, 3], #[0, -2, 4, -4, 3])]

/-- The lowest and the highest floor that is drawn. -/
def drawnFloors : Int × Int := (-6, 6)

/-- The sign for a wall that is far above or below: an arrow out of the row, with the floor of the
wall. -/
def farWall (j : Nat) (m : Int) : Elem Num :=
  let up := 0 < m
  let e : Rat := if up then 1 else -1
  let y := rows.height (if up then drawnFloors.2 else drawnFloors.1)
  -- the numbers of neighboring rows and the edge of the picture leave little room
  let aside : Rat := if j == 0 then 4 / 100 else if j == 4 then 1 / 100 else 0
  scope
    [ arrow (.pt (spot (rowX j) (y + e * 5 / 100))) (.pt (spot (rowX j) (y + e * 15 / 100)))
        |>.stroke (ink goodRole) |>.width (8 / 5),
      tag (spot (rowX j - aside) (y + e * 23 / 100)) (floorNumber m) .center (ink goodRole) ]

/-- The number of the floor `m` at the left of the rows. -/
def rowNumber (m : Int) (i : Ink) : Elem Num :=
  tag (spot (132 / 100) (rows.height m)) (floorNumber m) .east i

/-- The nearest wall at the floor `m` of the counter `j`: in the row if its floor is drawn. -/
def nearWall (j : Nat) (m : Int) : Elem Num :=
  if drawnFloors.1 ≤ m && m ≤ drawnFloors.2 then rows.wall j m else farWall j m

/-- The names of the walls other than that of the third counter below. -/
def otherWalls : List (String × Elem Num) :=
  rangeWalls.zipIdx.flatMap fun ((_, a, b), j) =>
    (if j == 2 then [] else [(s!"below{j}", nearWall j a)]) ++ [(s!"above{j}", nearWall j b)]

/-! ### The film -/

/-- The objects of the film, from back to front. -/
def stage : List (Elem Num) :=
  [ windowCircle middle (num (radius / 2)) |>.named "window",
    tag (spot (-107 / 100) (105 / 100)) "$r = 2.13$" .west |>.named "radius" ] ++
  (List.range 5).map (fun j => rows.shelves j (-6) 6 |>.named s!"row{j}") ++
  [ scope (rowNames (106 / 100)) |>.named "names",
    scope ((List.range 5).map (rowArrow (-182 / 100))) |>.named "arrows",
    scope ([4, 0, -2, -4].map fun m => rowNumber m (ink quietRole)) |>.named "numbers",
    rowNumber 2 (ink quietRole) |>.named "two",
    rowNumber 2 (ink goodRole) |>.named "wallTwo",
    rows.wall 2 (-5) |>.named "wall",
    tag (spot (132 / 100) (rows.height (-5))) "wall $-5$" .east (ink goodRole)
      |>.named "wallWord" ] ++
  otherWalls.map (fun (n, e) => e.named n) ++ tallies ++
  (List.range layerCount).map layerLines ++
  wallSteps.zipIdx.map (fun ((n, m), i) =>
    segment (.pt (turnedUp longX n)) (.pt (turnedUp longX m)) |>.stroke (ink goodRole)
      |>.width 5 |>.named s!"stair{i}") ++
  walkLines longX longPath ++
  (leaving longLeaf).zipIdx.map (fun (m, i) => failing longLeaf m |>.named s!"fail{i}") ++
  [ scope ((reached.getLast?.getD []).map fun n =>
      region (marker (turnedUp longX n) .circle 17 (ink focusRole)) (ink focusRole) (2 / 5))
      |>.named "halos" ] ++
  ((reached.getLast?.getD []).flatMap fun n => (leaving n).map (n, ·)).zipIdx.map
    (fun ((n, m), i) => failing n m |>.named s!"last{i}") ++
  (List.range layerCount).flatMap layerMarks ++
  (List.range 5).map (fun j => rowDot (rows.at_ j 0) |>.named s!"dot{j}") ++
  [ point (turnedUp longX zeroLabel) |>.named "walker" ]

/-- The time of the step number `i` of the walk: slow at first, then faster. -/
def pace (i : Nat) : Rat := if i < 4 then 6 / 5 else if i < 6 then 4 / 5 else 11 / 20

/-- The steps of the walk with the numbers from `k` on, counted in the picture. -/
def counted (k n : Nat) (d : Nat → Rat) : List (Clip Num) :=
  (centerWalk rows longX longPath k n d).zipIdx.map fun (c, i) =>
    seq [c, nextNumber "walked" (k + i + 1)]

/-- **Running out of room.** -/
def runningOutOfRoom : Scene Num := withPoster (name := "walls")
  { title := "Running out of room"
    description := "At the left a circular window, at the right five rows of floors, one for each \
      counter. A walker makes 14 steps in the window. Each step moves the dot of one counter by one \
      floor. The third counter comes to a wall at floor -5, where the walker finds a dead end and \
      turns back. Then all centers that can be reached appear, 131 in 23 steps, and none after \
      them. Every counter has stayed between its walls."
    width := filmWidth
    frame := boxedFrame
    stage := stage
    play :=
      [ beat "start" "The same radius, another point. Beside the window stand its five counters, \
            all on floor 0."
          [ allIn showTime [fadeIn "names", fadeIn "numbers", fadeIn "two"],
            lagged (1 / 4) ((List.range 5).map fun j => fadeIn s!"row{j}"),
            lagged (1 / 4) ((List.range 5).map fun j => fadeIn s!"dot{j}") ],
        beat "one" "Each step moves one counter by one floor. The small arrows say which way in the \
            window is up for each counter."
          (allIn showTime [fadeIn "arrows", fadeIn "walked0"] :: counted 0 4 pace),
        beat "down" "Nine steps later the third counter is on floor −4. Below it, floor −5 is a wall."
          (counted 4 9 pace ++
            [allIn 1 [create "wall", fadeIn "wallWord"]]),
        beat "deadEnd" "The next step touches the wall. No other step stays in the window: a dead \
            end."
          (counted 13 1 (fun _ => moveTime) ++
            [lagged (1 / 3) ((List.range 4).map fun i => fadeIn s!"fail{i}" |>.during (3 / 5))]),
        beat "back" "The walk has to turn back."
          [ allIn showTime ((List.range 4).map fun i => fadeOut s!"fail{i}"),
            allIn moveTime (centerStep rows longX longLeaf beforeLeaf), nextNumber "walked" 15 ],
        beat "every" "Now follow every possible walk at once. New centers appear for 23 steps."
          (allIn showTime (((List.range 14).map fun i => fadeOut s!"step{i}") ++
              ((List.range 5).map fun j => fadeOut s!"dot{j}") ++
              [fadeOut "walker", fadeOut "walked15"]) ::
            (List.range layerCount).map layerIn),
        beat "none" "The two centers found last are dead ends, so step 24 finds nothing new. There \
            are 131 centers, and no more."
          [ together (fadeIn "halos" ::
              (List.range 8).map fun i => fadeIn s!"last{i}" |>.during (4 / 5)),
            nextNumber "steps" 24 ],
        beat "walls" "Every counter has stayed between its walls. Most walls are far away: the green \
            numbers are their floors."
          [ allIn showTime (fadeOut "halos" :: (List.range 8).map fun i => fadeOut s!"last{i}"),
            lagged (1 / 8) (otherWalls.map fun (n, _) => fadeIn n |>.during showTime),
            allIn showTime [fadeOut "two", fadeIn "wallTwo"] ],
        beat "two" "Only two of the 144 steps are stairs at a wall. For this point the window \
            simply has no more centers to reach."
          [ lagged (1 / 2) [create "stair0", create "stair1"] ] ] }

end Room

end TDCSGFigures.Films.Boxed

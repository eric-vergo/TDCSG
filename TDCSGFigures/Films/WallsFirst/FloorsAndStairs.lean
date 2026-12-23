/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.WallsFirst.Star

/-!
# The film "Floors and stairs"

The six centers of the short walk with the value of the counter `n₂` beside each, and below the
window two shelves, the floors `0` and `-1`. A copy of each center goes to the shelf that its
counter names, and the steps go along. One step joins the two shelves (`shortFloors_spec`).

The centers and the steps in the window are exact. The places on the shelves are an illustration
(`shelfPlace`), and so are the curves that the steps become there.

## Main definitions

* `floorsAndStairs`: the film.
-/

namespace TDCSGFigures.Films.WallsFirst

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples
open TDCSGFigures.Films.Walls (middleLabel deadEnd centerMark floorWord shelfPlace shortFloors rim)

/-- The height of the shelf of the floor `m`. -/
def shelfY (m : Rat) : Rat := -37 / 20 + m * 7 / 10

/-- The place of the center `n` on its shelf. -/
def shelved (n : Label) : Pt :=
  let (x, m) := (shelfPlace.lookup n).getD (0, 0)
  spot (x * 3 / 5) (shelfY m)

/-- The way from the center number `i` to its number in the window. -/
def numberOffset (i : Nat) : Pt :=
  [ spot 0 (-9 / 50), spot (4 / 25) 0, spot (4 / 25) 0, spot (1 / 5) 0, spot (4 / 25) 0,
    spot (4 / 25) 0 ].getD i middle

/-- The way from the center `n` to its number on the shelf. The stair starts under `e₀`, so the
number of `e₀` is beside it. -/
def shelfOffset (n : Label) : Pt :=
  if n == middleLabel then spot (7 / 50) (-9 / 50) else spot 0 (-9 / 50)

/-- The value of a counter with a true minus sign. -/
def counterWord (m : Int) : String := s!"${m}$"

/-- The numbers beside the centers in the window, as the objects `pre-n-i`. -/
def starNumbers (pre : String := "") : List (Elem Num) :=
  shortFloors.zipIdx.map fun ((n, m), i) =>
    tag (vadd (starPlace n) (numberOffset i)) (counterWord m) |>.named s!"{pre}n{i}"

/-- The point that is the part `t` of the way from `a` to `b`. -/
def between (a b : Pt) (t : Rat) : Pt := vadd a (vsmul (num t) (vsub b a))

/-- The step from `e₀` to the center `n` while they go to the shelves: `e₀` has done the part `u` of
its way and `n` the part `v` of its own. A step on a shelf is bent, since the shelf has the centers
of other steps between its ends. -/
def movingEdge (n : Label) (u v : Rat) : Elem Num :=
  let a := between (starPlace middleLabel) (shelved middleLabel) u
  let b := between (starPlace n) (shelved n) v
  let across := (shelved n).1 - (shelved middleLabel).1
  let rise := num (11 / 20 * u) * (if klt across 0 then -across else across)
  let m := between a b (1 / 2)
  draw (Path.start (.pt a) |>.quadTo (.pt (m.1, m.2 + rise)) (.pt b)) |>.width (6 / 5)

/-- The two shelves with their names. -/
def twoShelves : List (Elem Num) :=
  [0, -1].flatMap fun (m : Int) =>
    let y := shelfY m
    [ segment (.pt (spot (-7 / 5) y)) (.pt (spot (7 / 5) y)) |>.faint |>.width (6 / 5)
        |>.named s!"shelf{m}",
      tag (spot (-151 / 100) y) (floorWord m) .east |>.named s!"name{m}" ]

/-- The time in which a center goes to its shelf. All that goes with it takes the same time, so that
the steps stay joined to their centers. -/
def sortTime : Rat := 9 / 5

/-- The copy of the center number `i` goes to its shelf, with its number. -/
def sortCenter (n : Label) (i : Nat) : List (Clip Num) :=
  let v := vsub (shelved n) (starPlace n)
  [ slide s!"copy-c{i}" v |>.during sortTime,
    slide s!"copy-n{i}" (vadd v (vsub (shelfOffset n) (numberOffset i))) |>.during sortTime ]

/-- The number of the dead end in `shortLabels`. -/
def deadIndex : Nat := shortLabels.idxOf deadEnd

/-- The names of the copies of the centers and of their numbers. -/
def copyNames : List String :=
  (List.range 6).flatMap fun i => [s!"copy-c{i}", s!"copy-n{i}"]

/-- The steps that go to the shelves: `e₀` and the centers of floor `0` have done the part `ground`
of their ways, and the dead end the part `below`. -/
def movingEdges : List ((String → Rat) → Elem Num) :=
  outerLabels.map fun (n, _) => tracking fun v =>
    movingEdge n (v "ground") (v (if n == deadEnd then "below" else "ground"))
      |>.onLayer .background

/-- The centers that stay on floor `0`, with their numbers. -/
def groundLabels : List (Label × Nat) := shortLabels.zipIdx.filter (·.1 != deadEnd)

/-- **Floors and stairs.** -/
def floorsAndStairs : Scene Num := withPoster (name := "stair")
  { title := "Floors and stairs"
    description := "A circular window with six centers and a number beside each, the value of one \
      counter: five times 0 and once -1. Below, copies of the centers go to two shelves, five to \
      floor 0 and one to floor -1. One step joins the two shelves, the stair."
    width := filmWidth
    frame := { center := (-1 / 4, -4 / 5), height := 4, aspect := 1 }
    trackers := [("ground", 0), ("below", 0)]
    derived := movingEdges
    stage :=
      [windowCircle middle rim |>.named "window"] ++ twoShelves ++ starEdges ++
      [boldStep (starPlace deadEnd) (starPlace middleLabel) |>.named "stairAbove"] ++
      starMarks ++ starNumbers ++
      [ boldStep (shelved deadEnd) (shelved middleLabel) |>.named "stairBelow",
        tag (vadd (shelved deadEnd) (spot (1 / 10) (3 / 10))) "stair" .west (ink focusRole)
          |>.named "stairWord" ] ++
      starMarks "copy-" ++ starNumbers "copy-"
    play :=
      [ beat "numbers" "The third counter, $n_2$, at each center. (We number them from 0.)"
          [lagged (1 / 3) ([0, 1, 2, 3, 4, 5].map fun i => fadeIn s!"n{i}")],
        beat "sort" "Sort the centers by this counter. Five are on floor 0, one is on floor −1."
          [ together (["shelf0", "name0", "shelf-1", "name-1"].map fadeIn),
            together (copyNames.map appear),
            together (groundLabels.flatMap (fun (n, i) => sortCenter n i) ++
              [set "ground" 1 |>.during sortTime] ++
              (starNames ++ (List.range 6).map fun i => s!"n{i}").map (fade · (1 / 2))),
            wait (1 / 2),
            together ((set "below" 1 |>.during sortTime) :: sortCenter deadEnd deadIndex) ],
        beat "stair" "One step joins the two floors. It is the stair between them."
          [ create "stairBelow", fadeIn "stairWord", wait (2 / 5),
            together (create "stairAbove" ::
              [s!"c{deadIndex}", s!"n{deadIndex}", "c1", "n1"].map (fade · 1)) ] ] }

end TDCSGFigures.Films.WallsFirst

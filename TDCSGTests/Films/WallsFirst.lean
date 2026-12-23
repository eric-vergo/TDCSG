/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Walls.TipAndLine
import TDCSGFigures.Films.WallsFirst
import TDCSGTests.Films.Steps

/-!
# The films of the first part of the chapter "Walls": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered"
changes one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.WallsFirst

open PILean PILean.Exact PILean.Picture.Vec PILean.Scene
open TDCSGFigures TDCSGFigures.Films TDCSGFigures.Films.WallsFirst TDCSGFigures.Examples
open TDCSGFigures.Films.Walls (startLabel middleLabel deadEnd failedPlaces turnedPlace combAt rim
  stairMiddle isInside shortFloors)

/-! ### The steps -/

#guard filmErrors WallsFirst.films == []
#guard aDeadEnd.pauses.map (·.1) == ["centers", "middle", "rim", "spokes", "back"]
#guard floorsAndStairs.pauses.map (·.1) == ["numbers", "sort", "stair"]
#guard whereStairsStand.pauses.map (·.1) ==
  ["turn", "middle", "comb", "slide", "floorOne", "floorTwo", "floorThree", "stack"]

/-! ### Comparisons -/

/-- Whether two numbers of the field are equal. -/
def same (x y : Num) : Bool := !klt x y && !klt y x

/-- Whether two points are equal. -/
def samePlace (p q : Pt) : Bool := same p.1 q.1 && same p.2 q.2

/-- Whether `x` is the decimal number `t`, given in thousandths, to the nearest one. -/
def reads (x : Num) (t : Int) : Bool :=
  klt (num ((t - 1 / 2 : Rat) / 1000)) x && klt x (num ((t + 1 / 2 : Rat) / 1000))

/-! ### A dead end -/

/-- The directions of the steps from the left center at `p` that stay in the window. -/
def stepsThatStay (p : Pt) : List Nat :=
  (List.range 5).filter fun j => isInside radius (vadd p (arrow5 j))

#guard shortLabels.all fun n => isInside radius (starPlace n)
#guard stepsThatStay (starPlace deadEnd) == [2]
#guard samePlace (vadd (starPlace deadEnd) (arrow5 2)) (starPlace middleLabel)
-- Every end of a failed step is drawn outside the window, one step from the dead end, and in the
-- picture.
#guard failedPlaces.all fun n => !isInside radius (starPlace n) &&
  same (vnormSq (vsub (starPlace n) (starPlace deadEnd))) (num 1)
-- Altered: the same steps from the center `0` of the walk; and a smaller window, which the dead end
-- does not fit in.
#guard stepsThatStay (starPlace startLabel) != [2]
#guard !isInside (211 / 100) (starPlace deadEnd)

/-- Whether the frame `f` holds the place `p`. -/
def isInFrame (f : Scene.Frame) (p : Pt) : Bool :=
  let dx := p.1 - num f.center.1
  let dy := p.2 - num f.center.2
  let h := num (f.height / 2)
  let w := num (f.height * f.aspect / 2)
  klt dx w && klt (-dx) w && klt dy h && klt (-dy) h

#guard (failedPlaces ++ shortLabels).all fun n => isInFrame deadEndFrame (starPlace n)
-- Altered: a frame as high as the window does not hold the open ends.
#guard !failedPlaces.all fun n =>
  isInFrame { deadEndFrame with center := (0, 0), height := 23 / 10 } (starPlace n)

/-- The gap between the dead end and the rim, as the inset shows it, in units of the picture:
whether it is between `lo` and `hi`. The distance `d` of the center is between `rim - hi/k` and
`rim - lo/k`. -/
def gapShown (lo hi : Rat) : Bool :=
  let k := rimMagnifier.factor
  let d2 := vnormSq (starPlace deadEnd)
  let sq := fun (q : Rat) => num ((radius / 2 - q / k) * (radius / 2 - q / k))
  klt (sq hi) d2 && klt d2 (sq lo)

-- The gap is `0.0076`, and the inset shows it as `0.12`, a quarter of its radius.
#guard gapShown (12 / 100) (123 / 1000)
-- Altered: a gap of `0.0066`.
#guard !gapShown (105 / 1000) (106 / 1000)

/-! ### Floors and stairs -/

/-- Whether the center `n` is drawn on the shelf of the floor `m`. -/
def isOnShelf (n : Label) (m : Int) : Bool := same (shelved n).2 (num (shelfY m))

#guard shortFloors.all fun (n, m) => isOnShelf n m
#guard (shortLabels.filter (isOnShelf · 0)).length == 5
#guard shortLabels.filter (isOnShelf · (-1)) == [deadEnd]
#guard (shortLabels.map (counterWord <| ·.getD 2 0)) == ["$0$", "$0$", "$0$", "$-1$", "$0$", "$0$"]
-- Altered: the counter `n₃` would put another center on floor `-1`.
#guard !shortLabels.all fun n => isOnShelf n (n.getD 3 0)
-- No two centers share a place on the shelves.
#guard (shortLabels.zipIdx.all fun (n, i) => shortLabels.zipIdx.all fun (m, k) =>
  i == k || !samePlace (shelved n) (shelved m))

/-! ### Where the stairs stand -/

-- The turn of the film, by two fifths clockwise, takes each center to its place in the turned
-- window.
#guard shortLabels.all fun n =>
  let p := starPlace n
  let u := arrow5 3
  samePlace (p.1 * u.1 - p.2 * u.2, p.1 * u.2 + p.2 * u.1) (turnedPlace n)
-- Altered: a turn by one fifth.
#guard !shortLabels.all fun n =>
  let p := starPlace n
  let u := arrow5 4
  samePlace (p.1 * u.1 - p.2 * u.2, p.1 * u.2 + p.2 * u.1) (turnedPlace n)

-- Each rest of the slides shows the comb of its floor: `m + 1` slides from floor `-1` lead there.
-- Altered: one slide fewer does not.
#guard filmFloors.all fun m => lineNumbers.all fun k =>
  same (combAt (-1) k + num (m + 1) * slideStep) (combAt m k) &&
    !same (combAt (-1) k + num m * slideStep) (combAt m k)

-- The numbers in the picture: 0.557, 1.118, and 0.618 of the spacing.
#guard samePlace (midpointOf deadEnd) (stairMiddle, (turnedPlace deadEnd).2)
#guard reads (-stairMiddle) 557 && reads (combAt (-1) 1 - combAt (-1) 0) 1118
#guard same (combAt 0 0 - combAt (-1) 0) slideStep
-- Altered: the next number, and the slide by a whole step `φ L`.
#guard !reads (-stairMiddle) 556 && !reads (combAt (-1) 1 - combAt (-1) 0) 1119

/-- Whether the way `x` is the part `0.618` of the spacing, to the nearest thousandth. -/
def isPart (x : Num) : Bool :=
  klt (num (6175 / 10000) * ofSqrt5 period) x && klt x (num (6185 / 10000) * ofSqrt5 period)

#guard isPart slideStep
#guard !isPart (slideStep + ofSqrt5 period)

/-- The number of the line of the comb of floor `m` on which the midpoint of the stair up from `n`
lies. -/
def lineOfStair (m : Int) (n : Label) : Option Int :=
  lineNumbers.find? fun k => same (midpointOf n).1 (combAt m k)

/-- Whether `n` is the label of a left center on floor `m`. -/
def isLeftOnFloor (m : Int) (n : Label) : Bool := weight n == 0 && n.getD 2 0 == m

-- The stairs of the picture go up from left centers on floor -1, three on each of four lines.
#guard moreStairs.all (isLeftOnFloor (-1))
#guard [-1, 0, 1, 2].map (fun k =>
  ((deadEnd :: moreStairs).filter (lineOfStair (-1) · == some k)).length) == [3, 3, 3, 3]
-- Altered: on the comb of the next floor there is none of them.
#guard moreStairs.all fun n => (lineOfStair 0 n).isNone
-- No two of them have the same place.
#guard ((deadEnd :: moreStairs).zipIdx.all fun (n, i) => (deadEnd :: moreStairs).zipIdx.all
  fun (m, k) => i == k || !samePlace (midpointOf n) (midpointOf m))

-- On every floor of the film the line nearest to the center is that of the table, and the lines
-- that are drawn go beyond both sides of the picture.
#guard (filmFloors.zip [-557, 134, -293, 398, -29]).all fun (m, t) =>
  lineNumbers.any fun k => reads (combAt m k) t
#guard filmFloors.all fun m => klt (combAt m (-5)) (num (-49 / 20)) &&
  klt (num (31 / 20)) (combAt m 2)
#guard filmFloors.all fun m => klt (num (9 / 4)) (combAt m 3)
-- Each row shows all lines of its part: neighbors in the list, and none missing at the ends.
#guard filmFloors.map (fun m => (rowNumbers m).length) == [4, 3, 3, 3, 3]
#guard filmFloors.all fun m => match (rowNumbers m).head?, (rowNumbers m).getLast? with
  | some a, some b => b - a + 1 == (rowNumbers m).length &&
      !klt (num (-rowHalf)) (combAt m (a - 1)) && !klt (combAt m (b + 1)) (num rowHalf)
  | _, _ => false

end TDCSGTests.Films.WallsFirst

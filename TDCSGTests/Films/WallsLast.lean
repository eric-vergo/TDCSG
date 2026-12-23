/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.WallsLast
import TDCSGTests.Films.Steps

/-!
# The films of the last part of the chapter "Walls": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered"
changes one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.WallsLast

open PILean PILean.Exact PILean.Scene TDCSGFigures TDCSGFigures.Films TDCSGFigures.Films.Walls
open TDCSGFigures.Films.WallsLast TDCSGFigures.Examples

/-! ### The steps -/

#guard filmErrors WallsLast.films == []

/-! ### Fast floating-point values -/

/-- Whether the two floating-point values of a number differ by rounding alone. -/
def agrees (x y : Num) : Bool :=
  (instQuickNum.approx x - instApproxNum.approx y).abs < 1e-12

#guard ((intsFrom (-60) 121).map (onCircle <| rollPlace ·) ++ [spot (-7 / 3) lastRadius,
  spot (1 / 3 ^ 60) (-(3 ^ 40) / 7 ^ 23)]).all fun p => agrees p.1 p.1 && agrees p.2 p.2
-- Altered: a number that is a millionth away.
#guard !agrees root5 (root5 + num (1 / 10 ^ 6))

/-! ### The line that rolls up -/

/-- Whether two points of the picture are less than `10⁻⁶` apart in each direction. -/
def close (p q : Rat × Rat) : Bool :=
  Rat.abs (p.1 - q.1) < 1 / 10 ^ 6 && Rat.abs (p.2 - q.2) < 1 / 10 ^ 6

/-- Whether the points of a comb, a spacing apart, are one point when the line is rolled up to
`b`. -/
def onePoint (b s : Rat) : Bool :=
  [-2, -1, 1, 2].all fun k => close (rolled b s).1 (rolled b (s + k)).1

#guard (intsFrom (-13) 27).all fun m => onePoint 1 (rollPlace m)
-- Altered: rolled up to nine tenths.
#guard !onePoint (9 / 10) (rollPlace 0)

/-- Whether the place is on the circle of the picture. -/
def onRing (p : Rat × Rat) : Bool :=
  Rat.abs (p.1 * p.1 + p.2 * p.2 - ringRadius * ringRadius) < 1 / 10 ^ 6

#guard (intsFrom (-60) 121).all fun m => onRing (rolled 1 (rollPlace m)).1
#guard !onRing (rolled (9 / 10) (rollPlace 0)).1

-- The straight line keeps all lengths: the drawn lines of the floor `0` are the comb of that floor.
#guard (intsFrom (-1) 3).all fun k => (combLine rollX 0 0 k).any fun x =>
  close (rolled 0 (rollPlace 0 + k)).1 (rational x, 0)
-- Altered: the comb of the next floor.
#guard !(combLine rollX 0 1 0).any fun x => close (rolled 0 (rollPlace 0)).1 (rational x, 0)

-- The points `-2` to `2` of the comb are all that lie on the part of the line that is drawn.
#guard (intsFrom (-6) 13).filter (fun (k : Int) => Rat.abs (rollPlace 0 + k) ≤ tapeEnd) ==
  [-2, -1, 0, 1, 2]

/-! ### Walls keep coming -/

#guard nearWalls == [-10, -2, 3, 11]
-- A mark is drawn in the free arc exactly for a wall. Altered: the arc of a larger radius.
#guard (intsFrom (-60) 121).all fun m =>
  (1 / 2 - rollArc < Rat.abs (rollPlace m)) == (rollWalls rollX farReach).contains m
#guard !(intsFrom (-13) 27).all fun m => (1 / 2 - arcOf 2 < Rat.abs (rollPlace m)) ==
  nearWalls.contains m

-- The floors that come late are those from 14 to 60 in both directions, each once. Altered: to 63.
#guard lateFloors.flatten.mergeSort == (intsFrom (-60) 121).filter (13 < ·.natAbs)
#guard lateFloors.flatten.mergeSort != (intsFrom (-63) 127).filter (13 < ·.natAbs)

/-- Whether the turn `t` takes the mark of each floor to the mark of the next one. -/
def turnsUp (t : Rat) : Bool :=
  (intsFrom (-13) 26).all fun m =>
    close (rolled 1 (rollPlace m + t)).1 (rolled 1 (rollPlace (m + 1))).1

#guard turnsUp floorTurn
#guard !turnsUp (618 / 1000)

-- The marks that turn as a whole are those of the other window center. Altered: turned back.
#guard (intsFrom (-60) 121).all fun m =>
  close (rolled 1 (rollPlace m + startTurn rollX (1 / 2))).1 (rolled 1 (placeOn (1 / 2) 0 m)).1
#guard !close (rolled 1 (rollPlace 0 - startTurn rollX (1 / 2))).1
  (rolled 1 (placeOn (1 / 2) 0 0)).1

/-- The ways from each wall of the list to the next. -/
def ways (ws : List Int) : List Int := (ws.zip ws.tail).map fun (m, m') => m' - m

#guard (rollX :: otherStarts).all fun x => (ways (rollWalls x farReach)).all (· ≤ 8)
-- The brackets are between a wall and the next one, eight floors higher.
#guard ((rollX :: otherStarts).zip longGaps).all fun (x, (lo, hi)) =>
  hi - lo == 8 && (rollWalls x farReach).filter (fun m => lo ≤ m && m ≤ hi) == [lo, hi]
-- Altered: the brackets of another window center.
#guard !((otherStarts ++ [rollX]).zip longGaps).all fun (x, (lo, hi)) =>
  (rollWalls x farReach).filter (fun m => lo ≤ m && m ≤ hi) == [lo, hi]

/-- Whether after every wall there is another at most eight floors higher, wherever the point is.
Five floors turn the point by `δ = 5 (φ - 1) - 3 > 0` and eight floors by `-δ'` with
`δ' = 5 - 8 (φ - 1) > 0`, up to full turns. If the arc is longer than `δ + δ'`, each of its points
stays in it under one of the two. -/
def eightDo (r2 : QSqrt5) : Bool :=
  let g := phi - rat 1
  let d := g * rat 5 - rat 3
  let d' := rat 5 - g * rat 8
  QSqrt.lt (rat 0) d && QSqrt.lt (rat 0) d' && QSqrt.lt (d + d') (arcHalf r2 * rat 2)

#guard eightDo rollRadiusSq
-- Altered: at 1.9 the arc is too short for this.
#guard !eightDo (rat (19 / 10 * (19 / 10)))

/-! ### No walls left -/

-- The arc that is drawn is that of the data. Altered: at another radius.
#guard [9 / 5, 2, 213 / 100, 2141 / 1000].all fun r =>
  Rat.abs (arcOf r - arcPart (rat (r * r))) < 1 / 10 ^ 9
#guard !(Rat.abs (arcOf 2 - arcPart (rat (2001 / 1000 * (2001 / 1000)))) < 1 / 10 ^ 9)

/-- The radii at which the film rests with the tower of the floors `-13, …, 13`. -/
def restRadii : List Rat := [9 / 5, 19 / 10, 39 / 20, 2, 213 / 100, 2141 / 1000]

-- At each rest the walls are drawn whole, and no other floor is.
#guard restRadii.all fun r => fourWalls.all fun m =>
  wallShown r m == if (rowWalls r).contains m then 1 else 0
#guard restRadii.all fun r => (rowWalls r).all fourWalls.contains
-- Altered: between two rests the walls of the rest before are not those that are drawn.
#guard !fourWalls.all fun m => wallShown (193 / 100) m == if (rowWalls 2).contains m then 1 else 0

-- Among the floors that the lowered tower shows, the two are the only walls. Altered: at 2.13.
#guard wallsAmong (rat (2141 / 1000 * (2141 / 1000))) shortX 2 (intsFrom (-240) 481) == nextWalls
#guard wallsAmong radiusSq shortX 2 (intsFrom (-240) 481) != nextWalls

-- The mark of floor `-1` is in the inset at both magnifications, in the arc at 2.13, and outside it
-- at 2.141 by more than its own radius of `7/2` points at the magnification 40.
#guard topFactors.all fun k => k * -(rolled 1 (lastPlace (-1))).1.1 < (topMagnifier k).radius
#guard 0 < depth (213 / 100) (-1)
#guard depth (2141 / 1000) (-1) * Near.twoPi * ringRadius * 40 * (filmWidth * 10 / 46) < -7 / 2
-- Altered: at the magnification 12 the mark would touch the arc.
#guard -7 / 2 < depth (2141 / 1000) (-1) * Near.twoPi * ringRadius * 12 * (filmWidth * 10 / 46)

-- The marks of the two far walls are in the arc at 2.141, and their bars are drawn whole. At the
-- last radius both bars are gone. The marks are inside the inset.
#guard nextPlaces.all fun s => nextShown (2141 / 1000) s == 1 && nextShown lastRadius s == 0 &&
  Rat.abs (rolled 1 s).1.1 * 40 < (topMagnifier 40).radius
-- Altered: floor `-1` would not be drawn as a far wall. At 2.1475 only the bar of `-234` is left.
#guard nextShown (2141 / 1000) (lastPlace (-1)) == 0
#guard nextPlaces.map (fun s => decide (nextShown (21475 / 10000) s > 0)) == [true, false]
#guard wallsAmong (rat (21475 / 10000 * (21475 / 10000))) shortX 2 nextWalls == [-234]

-- At the last radius the arc is a point.
#guard Rat.abs (arcOf lastRadius) < 1 / 10 ^ 9 && arcOf lastRadius < 1 / 10 ^ 9

/-- How many lines of the comb, moved by `u` spacings, are in the strip that reaches `half` of a
spacing to each side. -/
def linesInStrip (half u : Rat) : Nat :=
  ((intsFrom (-3) 6).filter fun (k : Int) => Rat.abs (slideStart + u + k) ≤ half).length

-- While the lines slide, one is in the strip of the whole spacing. Altered: at 2.13 none is at the
-- start, where the lines are those of the wall `-1`.
#guard (List.range 151).all fun (i : Nat) => linesInStrip (1 / 2) (i / 100) == 1
#guard linesInStrip (1 / 2 - arcOf (213 / 100)) 0 == 0

end TDCSGTests.Films.WallsLast

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.OtherWalls
import TDCSGTests.Films.Steps

/-!
# The films of the chapter "Walls again": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered" changes
one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.OtherWalls

open PILean PILean.Exact PILean.Picture.Vec PILean.Scene TDCSGFigures TDCSGFigures.Films
open TDCSGFigures.Early TDCSGFigures.Films.OtherWalls TDCSGFigures.Films.OneWall

/-! ### The steps -/

#guard filmErrors OtherWalls.films == []
#guard oneWall.pauses.map (·.1) == ["steps", "floors", "strip", "wall", "cap", "through", "copy",
  "count", "all", "heights", "turn", "barely", "critical", "climb"]

/-- Whether two numbers differ by less than `2⁻²⁰`. -/
def close (x y : Q2) : Bool := QSqrt.lt (x - y) (rat2 (1 / 2 ^ 20)) &&
  QSqrt.lt (y - x) (rat2 (1 / 2 ^ 20))

/-- Whether two places are the same to `2⁻²⁰`. -/
def closePlaces (p q : Spot) : Bool := close p.1 q.1 && close p.2 q.2

/-! ### Lines, strip and wall -/

/-- The lines that the film draws for the floor `u` in the window. -/
def drawnLines (u : Rat) : List Q2 := (intsFrom (-2) 7).map (lineAt u)

/-- The number of the drawn lines of the floor `u` in the strip. -/
def inStrip (u : Rat) : Nat := ((drawnLines u).filter isInStrip).length

#guard [-2, -1, 0].map inStrip == [1, 1, 0]
-- Every line that meets the window is drawn, on each of the three floors.
#guard [-2, -1, 0].all fun (u : Rat) =>
  QSqrt.lt (lineAt u (-2)) (rat2 (-rimAt)) && QSqrt.lt (rat2 rimAt) (lineAt u 4)

/-- Whether the midpoint of a stair is on a drawn line of the floor `u`. -/
def standsOn (u : Rat) (v w : Vertex) : Bool := (drawnLines u).contains (middleOf v w).2

/-- The step number `i` of the approach is a stair whose midpoint is on a line of the floor `u`. -/
def approachStands (u : Rat) (i : Nat) : Bool :=
  let v := approach.getD i start
  let w := approach.getD (i + 1) start
  v.h != w.h && standsOn u v w

#guard approachStands (-2) 1 && approachStands (-1) 3
#guard standsOn 0 leftFoot capPoint && standsOn 0 capPoint rightFoot
-- Altered: the lines of another floor, and a step that is no stair.
#guard !approachStands (-1) 1 && !standsOn (-1) leftFoot capPoint && !approachStands (-2) 0

/-! ### The insets -/

/-- Whether an inset about `c` with the magnification `k` shows the place `p`. -/
def isShown (k : Rat) (c : Rat × Rat) (p : Spot) : Bool :=
  QSqrt.lt (distSq p (at_ c.1 c.2)) (rat2 ((insetRadius / k) ^ 2))

-- The first inset shows the midpoint of the stair, on the line, and the edge of the strip under it.
#guard isShown insetFactor edgeSource (middleOf leftFoot capPoint) &&
  isShown insetFactor edgeSource (rat2 edgeSource.1, stripAt)
-- The second inset shows the end of the last step and the rim, at `1.71` and at the last radius.
#guard isShown insetFactor endSource forbiddenEnd && [rimAt, lastRim].all fun r =>
  isShown insetFactor endSource (vsmul (rat2 (r / lastRim)) forbiddenEnd)
-- Altered: at 800 times the edge of the strip, and the rim at `1.71`, are outside the insets.
#guard !isShown 800 edgeSource (rat2 edgeSource.1, stripAt) &&
  !isShown 800 endSource (vsmul (rat2 (rimAt / lastRim)) forbiddenEnd)

/-! ### The walk -/

-- The seven failed steps end outside the window. Altered: the step back up does not.
#guard copyFails.all fun v => !inWindowOf (rat2 (rimAt * rimAt)) (positionAt v)
#guard !copyFails.contains capPoint && inWindowOf (rat2 (rimAt * rimAt)) (positionAt capPoint)

-- On the shelves no place is above the wall. Altered: without the correction the caps are.
#guard walk.all fun v => shelfY (countedFloor v) ≤ shelfY 0
#guard !(walk.all fun v => shelfY (floorAt v) ≤ shelfY 0)
#guard walk.all fun v => floors.contains (countedFloor v)

-- The drawn caps contain the places that they mark. Altered: the feet of the stairs are below them.
#guard QSqrt.lt (rat2 drawnThreshold) (heightAt capPoint) &&
  QSqrt.lt (rat2 (drawnThreshold - 1)) (heightAt copyPoint) &&
  QSqrt.lt (rat2 drawnThreshold) cornerEight.1
#guard QSqrt.lt (heightAt leftFoot) (rat2 drawnThreshold)

/-! ### The two directions -/

/-- The point turned about the center of the window by the vector `u` of length one. -/
def turned (u p : Spot) : Spot := (p.1 * u.1 - p.2 * u.2, p.1 * u.2 + p.2 * u.1)

#guard walk.all fun v => turned (slant, slant) (positionAt v) == turnedPosition v
-- Altered: a turn by a quarter.
#guard !(walk.all fun v => turned (at_ 0 1) (positionAt v) == turnedPosition v)

-- Every place is on a drawn line in each direction, and the lines end at the rim.
#guard walk.all fun v => heights.contains (heightAt v) && turnedHeights.contains (turnedAt v)
#guard (heights ++ turnedHeights).all fun y =>
  close (rat2 (halfChord y ^ 2) + y * y) (rat2 (rimAt * rimAt))

-- Of the 64 places only one is on both bold lines. Altered: on one of them there are more.
#guard (walk.filter fun v => heightAt v == heightAt leftFoot && turnedAt v == turnedAt leftFoot)
  == [leftFoot]
#guard 1 < (walk.filter fun v => heightAt v == heightAt leftFoot).length

/-! ### The critical radius -/

-- The rational source of the inset is the end of the step, which the rim reaches at the last radius
-- only. Altered: at the radius `1.71` it is inside the end.
#guard closePlaces (at_ endSource.1 endSource.2) forbiddenEnd
#guard close (vnormSq forbiddenEnd) (rat2 (lastRim * lastRim))
#guard !close (vnormSq forbiddenEnd) (rat2 (rimAt * rimAt))

/-- The changes of floor that the heights of the steps of the visit at the critical radius ask for: a
stair goes one floor up or down, an upright step stays. -/
def criticalRises : List Int := (criticalVisit.zip criticalVisit.tail).map fun (p, q) =>
  if q.2 - p.2 == slant then 1 else if q.2 - p.2 == -slant then -1 else 0

/-- Whether the visit is drawn on the shelves of the floors that its steps lead to, from floor `0`. -/
def isTrueVisit (floors : List Int) : Bool :=
  floors.head? == some 0 && (floors.zip floors.tail).map (fun (m, n) => n - m) == criticalRises

#guard isTrueVisit criticalFloors
#guard criticalPlaces.map (·.2.2) == criticalFloors.map fun (m : Int) => rat2 (shelfY m)
-- Altered: the first stair is left out.
#guard !isTrueVisit [0, 0, 0, 2]

-- The last stair starts at the corner of the copy in its true width, whose cap ends at the rim.
-- Altered: the corner of the cap as it is drawn before is elsewhere.
#guard (criticalPlace 2).1 == (cornerEight.2, cornerEight.1 - rat2 1)
#guard close (vnormSq cornerEight) (rat2 (lastRim * lastRim))
#guard !close cornerEight.1 (rat2 drawnThreshold)

/-- The value of a tracked value at the pause point `name`. -/
def valueAt (x name : String) : Option Rat :=
  (oneWall.pauses.find? (·.1 == name)).map fun p => oneWall.valueAt x p.2.1

#guard valueAt "r" "barely" == some radiusAt && valueAt "r" "critical" == some (2 * lastRim) &&
  valueAt "r" "climb" == some (2 * lastRim)
#guard valueAt "u" "strip" == some (-1) && valueAt "u" "wall" == some 0

end TDCSGTests.Films.OtherWalls

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.OtherWalls

/-!
# Data of the film "One wall per direction" at the radius 1.71

The film follows the example of the chapter: eighths, `r = 1.71`, a walk through the point `0.854 i`
at the top of a window of the radius `0.855`, and the threshold `T = 0.853` of the cap. Below the
radius `A + B = 1 + √2/2 ≈ 1.7071` no stair has its midpoint outside the strip, so the example has to
lie between this radius and the critical one, `√(10 - 5√2) ≈ 1.7114`.

A vertex has the coefficients of `TDCSGFigures.Data.Films.OtherWalls`, and its position is that of the
vertex there, moved up by `0.005`. The two walks have the same 64 vertices (`walkAt_spec`). The floor
of a vertex is counted so that the foot of the stairs to the cap is on floor `0`.

All theorems are evaluated by the kernel. They concern this one example.

## Main results

* `walkAt_spec`: the walk, its vertices and edges.
* `cap_spec`: the threshold serves the proof at this radius.
* `visit_spec`: a visit to the cap and to its copy, with floors, marks and counted floors.
* `copy_spec`: from the copy of the cap the only step that stays goes back up.
* `stairs_spec`: the midpoints of the stairs, on the lines of their floors and in the strip.
* `walls_spec`: floor `0` is a wall, and the next one below is floor `-577`.
* `heights_spec`: fifteen heights in each of two directions, which determine the place.
* `critical_spec`: at the critical radius a visit climbs two floors.
-/

namespace TDCSGFigures.Films.OneWall

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Films TDCSGFigures.Films.OtherWalls

/-- The radius `1.71` of the disks. -/
def radiusAt : Rat := 171 / 100

/-- The radius `0.855` of the window. -/
def rimAt : Rat := radiusAt / 2

/-- The height `0.854` of the point in the cap. -/
def topHeight : Rat := 854 / 1000

/-- The height `T = 0.853` at which the cap begins. -/
def capFrom : Rat := 853 / 1000

/-- The height of a vertex. -/
def heightAt (v : Vertex) : Q2 := v.height + rat2 (topHeight - startHeight)

/-- The position of a vertex, sideways part first. -/
def positionAt (v : Vertex) : Q2 × Q2 := (v.side, heightAt v)

/-- Whether a point lies in the window of the squared radius `r2`. -/
def inWindowOf (r2 : Q2) (p : Q2 × Q2) : Bool := QSqrt.le (p.1 * p.1 + p.2 * p.2) r2

/-- Whether the vertex lies in the window at the radius `1.71`. -/
def isIn (v : Vertex) : Bool := inWindowOf (rat2 (rimAt * rimAt)) (positionAt v)

/-- The neighbors of the vertex at the radius `1.71`. -/
def neighborsAt (v : Vertex) : List Vertex := ((List.range 8).map v.step).filter isIn

/-- The floor of a vertex: the counter of the slanted steps, `0` at the foot of the stairs to the
cap. -/
def floorAt (v : Vertex) : Int := v.h + 1

/-- The mark of a vertex: `1` in the cap and in its copy one step lower, `-1` in their mirror images,
and `0` elsewhere. -/
def markOf (v : Vertex) : Int :=
  let (x, y) := positionAt v
  let inCaps := fun (y : Q2) => QSqrt.le (rat2 capFrom) y ||
    QSqrt.le (rat2 (capFrom - 1)) y && QSqrt.le y (rat2 (rimAt - 1))
  if QSqrt.le (x * x) (capHalf * capHalf) then
    if inCaps y then 1 else if inCaps (-y) then -1 else 0
  else 0

/-- The counted floor: the floor without the visit to a cap. -/
def countedFloor (v : Vertex) : Int := floorAt v - markOf v

/-- The point in the cap. -/
def capPoint : Vertex := start

/-- The point one step lower, in the copy of the cap. -/
def copyPoint : Vertex := start.step 6

/-- The left and the right foot of the two stairs to the cap. -/
def leftFoot : Vertex := start.step 5

@[inherit_doc leftFoot]
def rightFoot : Vertex := start.step 7

/-- The walk from the point in the cap, at `r = 1.71`, is that of the data at `r = 1.70`: it contains
this point, and each of its 64 vertices has the same neighbors, which are in it. It has 80 edges. -/
theorem walkAt_spec :
    walk.contains capPoint = true ∧ walk.length = 64 ∧ edges.length = 80 ∧
      walk.all (fun v => isIn v && neighborsAt v == v.neighbours &&
        (neighborsAt v).all walk.contains) = true := by
  decide +kernel

/-- The threshold serves the proof at `r = 1.71`: it is below the corner `X = 1/2 + √2/4`; the part of
the window above it is narrower than `Y` on each side; and a slanted step up from the cap, or from its
copy, leaves the window. The cap is `0.002` deep. -/
theorem cap_spec :
    1 / 2 < capFrom ∧ QSqrt.lt (rat2 capFrom) ⟨1 / 2, 1 / 4⟩ = true ∧
      rimAt - capFrom = 2 / 1000 ∧
      QSqrt.lt (rat2 (rimAt * rimAt)) (rat2 (capFrom * capFrom) + capHalf * capHalf) = true ∧
      QSqrt.lt (rat2 rimAt) (rat2 capFrom + slant) = true ∧
      inWindowOf (rat2 (rimAt * rimAt)) (slant - capHalf, rat2 (capFrom - 1) + slant) = false := by
  decide +kernel

/-- The walk that the film shows before the visit: a level step, a stair, an upright step, a stair. -/
def approach : List Vertex := ((farPath.take 6).drop 1).reverse

/-- The visit: up from the left foot, down to the right one, back up, down to the copy, back up, and
down to the left foot. -/
def visit : List Vertex :=
  [leftFoot, capPoint, rightFoot, capPoint, copyPoint, capPoint, leftFoot]

/-- The steps of the approach and of the visit are edges of the walk. The approach ends at the left
foot, on the floors `-2, -2, -1, -1, 0`. In the visit the floors are `0, 1, 0, 1, 1, 1, 0`, and the
counted floor stays at `0`. -/
theorem visit_spec :
    ((approach.zip approach.tail) ++ (visit.zip visit.tail)).all
        (fun (v, w) => (neighborsAt v).contains w) = true ∧
      approach.getLast? = some leftFoot ∧ approach.map floorAt = [-2, -2, -1, -1, 0] ∧
      approach.map markOf = [0, 0, 0, 0, 0] ∧
      visit.map floorAt = [0, 1, 0, 1, 1, 1, 0] ∧
      visit.map countedFloor = [0, 0, 0, 0, 0, 0, 0] ∧ (leftFoot == rightFoot) = false := by
  decide +kernel

/-- The seven steps from the copy of the cap that leave the window. -/
def copyFails : List Vertex := (List.range 8).map copyPoint.step |>.filter (!isIn ·)

/-- **From the copy the only way is back up.** The marked vertices are the point in the cap and the one
in the copy. -/
theorem copy_spec :
    neighborsAt copyPoint = [capPoint] ∧ copyFails.length = 7 ∧
      neighborsAt capPoint = [leftFoot, copyPoint, rightFoot] ∧
      walk.filter (markOf · != 0) = [capPoint, copyPoint] := by
  decide +kernel

/-! ### Lines and strip -/

/-- The height of the line number `k` of the floor `u`, on which stairs up from this floor have
their midpoints. Between two floors, where the lines slide in the film, `u` is not whole. -/
def lineAt (u : Rat) (k : Int) : Q2 := rat2 (topHeight + k) + slant * rat2 (u - 1 / 2)

/-- Half the width of the strip, `T - √2/4 ≈ 0.49945`. -/
def stripAt : Q2 := rat2 capFrom - ⟨0, 1 / 4⟩

/-- Whether the height is in the strip. -/
def isInStrip (y : Q2) : Bool := QSqrt.lt y stripAt && QSqrt.lt (-stripAt) y

/-- The place of the midpoint of two vertices. -/
def middleOf (v w : Vertex) : Q2 × Q2 :=
  let half := rat2 (1 / 2)
  ((v.side + w.side) * half, (heightAt v + heightAt w) * half)

/-- The stairs of the walk: its edges between two floors. -/
def stairs : List (Vertex × Vertex) := edges.filter fun (v, w) => v.h != w.h

/-- The stairs that touch no marked vertex. -/
def plainStairs : List (Vertex × Vertex) :=
  stairs.filter fun (v, w) => markOf v == 0 && markOf w == 0

/-- **All other stairs stand in the strip.** Of the 40 stairs two lead to the cap, with midpoints at the
height of a line of floor `0`, outside the strip by exactly `0.001`. The other 38 have their midpoints
in the strip, each on a line of the lower one of its two floors. -/
theorem stairs_spec :
    stairs.length = 40 ∧ plainStairs.length = 38 ∧
      stairs.all (fun (v, w) => (intsFrom (-4) 14).any fun k =>
        lineAt (min (floorAt v) (floorAt w) : Int) k == (middleOf v w).2) = true ∧
      plainStairs.all (fun (v, w) => isInStrip (middleOf v w).2) = true ∧
      [leftFoot, rightFoot].all (fun v => (middleOf v capPoint).2 == lineAt 0 0 &&
        lineAt 0 0 - stripAt == rat2 (1 / 1000)) = true := by
  decide +kernel

/-- The lines of the floor `m` between the heights `-1` and `1`. -/
def linesOf (m : Int) : List Q2 :=
  ((intsFrom (-(7072 * m) / 10000 - 5) 10).map (lineAt m)).filter fun y =>
    QSqrt.lt (rat2 (-1)) y && QSqrt.lt y (rat2 1)

/-- Whether the floor `m` is a wall: it has two lines between the heights `-1` and `1`, and neither is
in the strip. -/
def isWallAt (m : Int) : Bool := (linesOf m).length == 2 && (linesOf m).all (!isInStrip ·)

/-- **Floor `0` is a wall.** Its lines are at `0.50045` and `-0.49955`, both outside the strip, by
`0.001` and by less. The next wall below is floor `-577`; the floors `-1` and `-2` have one line in
the strip. -/
theorem walls_spec :
    (intsFrom (-580) 582).filter isWallAt = [-577, 0] ∧
      linesOf 0 = [lineAt 0 (-1), lineAt 0 0] ∧
      isBetween 0 (1 / 1000) (-stripAt - lineAt 0 (-1)) = true ∧
      [-1, -2].map (fun m => ((linesOf m).filter isInStrip).length) = [1, 1] := by
  decide +kernel

/-- The counted floors of the walk run from `-7` to `0`. -/
theorem floors_spec :
    (walk.map countedFloor).min? = some (-7) ∧ (walk.map countedFloor).max? = some 0 := by
  decide +kernel

/-! ### Two directions -/

/-- The entries of the list, each once. -/
def distinct {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) []

/-- The height of a vertex after the picture is turned by an eighth. -/
def turnedAt (v : Vertex) : Q2 := slant * (v.side + heightAt v)

/-- The heights of the walk. -/
def heights : List Q2 := distinct (walk.map heightAt)

/-- The heights of the walk after the turn. -/
def turnedHeights : List Q2 := distinct (walk.map turnedAt)

/-- **Two heights fix a place.** The 64 places have 15 different heights, and 15 after a turn by an
eighth, and no two places have both heights in common. -/
theorem heights_spec :
    heights.length = 15 ∧ turnedHeights.length = 15 ∧
      (distinct (walk.map fun v => (heightAt v, turnedAt v))).length = 64 := by
  decide +kernel

/-! ### The critical radius -/

/-- The square `5/2 - 5√2/4` of half the critical radius. -/
def criticalSquare : Q2 := ⟨5 / 2, -5 / 4⟩

/-- A rational number just below half the critical radius. -/
def lastRim : Rat := 8557061686 / 10000000000

/-- The visit at the critical radius: from a foot up to the corner of the cap, down to the corner of
the copy, and up a second stair, to a point on the rim. -/
def criticalVisit : List (Q2 × Q2) :=
  let (x, y) := cornerEight
  [(y - slant, x - slant), (y, x), (y, x - rat2 1), (y - slant, x - rat2 1 + slant)]

/-- The end of the step that stays impossible below the critical radius. -/
def forbiddenEnd : Q2 × Q2 := criticalVisit.getD 3 (rat2 0, rat2 0)

/-- **At the critical radius a visit climbs two floors.** The four places are in the window at the
critical radius, joined by a stair up, an upright step down and a second stair up. The last place is on
the rim, and at `r = 1.71` it is outside, by between `0.0007` and `0.0008`. The radius `lastRim` at
which the film stops is below half the critical radius by less than `10⁻⁹`. -/
theorem critical_spec :
    criticalVisit.all (inWindowOf criticalSquare) = true ∧
      (criticalVisit.zip criticalVisit.tail).map (fun (p, q) => (q.1 - p.1, q.2 - p.2)) =
        [(slant, slant), (rat2 0, rat2 (-1)), (-slant, slant)] ∧
      distSq forbiddenEnd (rat2 0, rat2 0) = criticalSquare ∧
      isBetween ((rimAt + 7 / 10000) ^ 2) ((rimAt + 8 / 10000) ^ 2) criticalSquare = true ∧
      isBetween (lastRim ^ 2) ((lastRim + 1 / 10 ^ 9) ^ 2) criticalSquare = true := by
  decide +kernel

end TDCSGFigures.Films.OneWall

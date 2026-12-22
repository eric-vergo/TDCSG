/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the films of the chapter on confinement

*Running out of room* follows the long walk of `TDCSGFigures.Data.RunningExamples`, at `r = 2.13`
and the window centre `x = 1/5`:

* `longMoves`: the counter that each of the 14 steps to the leaf changes.
* `longTree`: for each center of the component the center from which the search reaches it, for the
  growth layer by layer (`longLayers`).
* `rangeWalls`: the nearest wall on each side of the range of each counter.
* `longCamera`: a camera path for the 14 steps.

*The box* shows one counter between two walls that a walk touches both:

* `boxWalk`: at `r = 2.1317` and `x = 1/2`, the point `0`, a walk of 265 steps from `0` to the wall
  `-28` of the counter `n₂` and from there to the wall `27`.
* `componentRows`: the five counters of the component of `0` at `r = 1.95`, with their walls.

The still *Labels and places* counts the 511 places of the point `z = -0.6`.
-/

namespace TDCSGFigures.Films.Box

open PILean PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-! ### The long walk -/

/-- The directions of the 14 steps from `0` to the leaf `(0, 3, -5, 4, -2)`. -/
def longSteps : List Nat := [1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2]

/-- The counter each step of the long walk changes, and by how much. -/
def longMoves : List (Option (Nat × Int)) := counterMoves longPath

/-- The steps lead along `longPath`. Each of them moves one of the counters `1, 2, 3, 4` by one, up
and down in turn, and the counter `n₂` goes through `0, -1, -2, -3, -4, -5`. The counter `n₀` stays
at `0`. -/
theorem longMoves_eq :
    walkFrom zeroLabel longSteps = longPath ∧
      longMoves = (List.range 14).map (fun k =>
        some (longSteps.getD k 0, if k % 2 == 0 then 1 else -1)) ∧
      (longPath.map (·.getD 2 0)).eraseReps = [0, -1, -2, -3, -4, -5] ∧
      longPath.all (·.getD 0 0 == 0) = true := by
  decide +kernel

/-- For each center but `0` the first center of the layer before it that is joined to it. -/
def longTree : List (Label × Label) :=
  (longLayers.zip longLayers.tail).flatMap fun (l, l') =>
    l'.filterMap fun m => (l.find? fun n => (counterMove n m).isSome).map (·, m)

/-- The tree has 130 edges, one for each center but `0`, and each of them joins centers of the
window that differ by one step. The component has 144 edges, so 14 edges close a loop. -/
theorem longTree_spec :
    longTree.length = 130 ∧ longTree.map (·.2) = longLabels.tail ∧
      longTree.all (fun (n, m) =>
        windowTest 45369 10000 1 5 n && windowTest 45369 10000 1 5 m &&
          (counterMove n m).any fun (_, k) => k == if weight n == 0 then 1 else -1) = true := by
  rw [longTree, longLabels, longLayers, long_layers_eq]
  decide +kernel

/-- The range of each counter on the component (`TDCSGFigures.Examples.long_extent`), with the
nearest wall at or below its least value and at or above its greatest value. -/
def rangeWalls : List ((Int × Int) × (Int × Int)) :=
  [((-6, 1), (-87, 2)), ((-3, 6), (-16, 128)), ((-5, 4), (-5, 139)), ((-5, 4), (-5, 139)),
    ((-3, 6), (-16, 128))]

/-- **The walls of step 7.** The nearest walls on both sides of the range of each counter are those
of `rangeWalls`; between the walls and the range there is no other wall. -/
theorem rangeWalls_eq :
    rangeWalls.map (·.1) = [(-6, 1), (-3, 6), (-5, 4), (-5, 4), (-3, 6)] ∧
      ((List.range 5).zip rangeWalls).all (fun (j, (lo, hi), (a, b)) =>
        wallsBeyond radiusSq longX j lo hi 140 == (some a, some b)) = true := by
  decide +kernel

/-- **Floor `2` is a wall for the counter `n₀`.** The line of its comb nearest to the center is at
`14/5 - 3√5/2 ≈ -0.5541`. It is outside the strip by `41√5/32 - 458369/160000`, between `0.00015`
and `0.00016`. No center of the component is on the floor `2` or higher. -/
theorem floor_two_isWall :
    isGoodLevel radiusSq longX 0 2 = some true ∧
      nearestPlace longX 0 2 = some ⟨14 / 5, -3 / 2⟩ ∧
      goodMargin radiusSq longX 0 2 = some ⟨-458369 / 160000, 41 / 32⟩ ∧
      isBetween (15 / 100000) (16 / 100000) (⟨-458369 / 160000, 41 / 32⟩ : QSqrt5) = true ∧
      longLabels.all (fun n => n.getD 0 0 < 2) = true := by
  rw [longLabels, longLayers, long_layers_eq]
  decide +kernel

/-! ### The camera of the long walk -/

/-- A square of the plane of the window as the camera sees it: the center and half the width, in
twentieths. -/
structure View where
  /-- The abscissa of the center, in twentieths. -/
  x : Int
  /-- The ordinate of the center, in twentieths. -/
  y : Int
  /-- Half the width, in twentieths. -/
  half : Nat

/-- *Illustration.* A camera path for the 14 steps: the view while the walker stands at each of the
15 centers. It begins with the whole window, follows the walker at half his way from the center of
the window, and widens at the leaf so that the four failed spokes are in the picture. -/
def longCamera : List View :=
  [⟨4, 0, 25⟩, ⟨9, 7, 22⟩, ⟨9, 1, 18⟩, ⟨4, 3, 18⟩, ⟨-2, 4, 18⟩, ⟨-2, -2, 18⟩, ⟨4, 0, 18⟩,
    ⟨9, 2, 18⟩, ⟨9, -4, 18⟩, ⟨4, -2, 18⟩, ⟨-2, 0, 18⟩, ⟨-2, -6, 18⟩, ⟨4, -4, 18⟩, ⟨9, -2, 18⟩,
    ⟨20, -11, 27⟩]

/-- Whether the point is inside the view, at least `1/20` from its edge, decided with the enclosures
of its coordinates. -/
def View.shows (v : View) (z : Zeta5) : Bool :=
  let ok := fun (c : Int) (b : RatBall) =>
    decide (((c - v.half + 1 : Int) : Rat) / 20 ≤ b.lo) &&
      decide (b.hi ≤ ((c + v.half - 1 : Int) : Rat) / 20)
  ok v.x (PlanePoint.re z 20) && ok v.y (PlanePoint.im z 20)

/-- Every view shows the walker and the next center of his path, and the last one shows the leaf and
the ends of its four failed spokes. From one view to the next the center of the camera moves by at
most `0.7` in each coordinate. -/
theorem longCamera_shows :
    longCamera.length = 15 ∧
      ((longCamera.zip longPath).all fun (v, n) => v.shows (proj n)) = true ∧
      ((longCamera.zip longPath.tail).all fun (v, n) => v.shows (proj n)) = true ∧
      ([0, 1, 3, 4].all fun j =>
        (longCamera.getLast?.any (·.shows (proj (shift longLeaf j 1))))) = true ∧
      ((longCamera.zip longCamera.tail).all fun (v, w) =>
        (w.x - v.x).natAbs ≤ 14 && (w.y - v.y).natAbs ≤ 14) = true := by
  decide +kernel

/-! ### A counter between two walls -/

/-- The radius `2.1317` of the box. -/
def boxRadius : Rat := 21317 / 10000

/-- The directions of the steps from `0` to the wall below. -/
def boxDown : List Nat :=
  [1, 2, 3, 2, 1, 0, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0,
    1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 4, 3,
    2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2]

/-- The directions of the steps from the wall below to the wall above. -/
def boxUp : List Nat :=
  [2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 4, 3,
    2, 1, 2, 3, 4, 3, 2, 1, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0,
    1, 2, 3, 2, 1, 0, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1,
    0, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 4,
    3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 4, 3, 2, 1, 2, 3,
    4, 3, 2, 1, 2, 3, 4, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2]

/-- The walk from `0` to the wall below and on to the wall above. -/
def boxWalk : List Label := walkFrom zeroLabel (boxDown ++ boxUp)

/-- The dead end on the floor `-28`. -/
def boxLow : Label := #[-6, 21, -28, 23, -10]

/-- The dead end on the floor `28`, above the wall `27`. -/
def boxHigh : Label := #[7, -21, 28, -23, 10]

/-- The counter `n₂` along the walk. -/
def boxFloors : List Int := boxWalk.map (·.getD 2 0)

/-- **A walk that touches both walls.** The walk stays in the window at `r = 2.1317`, `x = 1/2`,
below the critical radius. After 88 steps it is at the dead end `boxLow` on the floor `-28`, after
265 steps at the dead end `boxHigh` on the floor `28`; each of the two has one neighbour. The
counter `n₂` stays between `-28` and `28` and takes both values once. -/
theorem boxWalk_spec :
    QSqrt.lt (rat (boxRadius * boxRadius)) threePlusPhi = true ∧
      boxWalk.all (windowTest 454414489 100000000 1 2) = true ∧
      boxWalk.length = 266 ∧ boxWalk[88]? = some boxLow ∧ boxWalk.getLast? = some boxHigh ∧
      (neighboursIn (windowTest 454414489 100000000 1 2) boxLow).length = 1 ∧
      (neighboursIn (windowTest 454414489 100000000 1 2) boxHigh).length = 1 ∧
      boxFloors.all (fun m => -28 ≤ m && m ≤ 28) = true ∧
      boxFloors.count (-28) = 1 ∧ boxFloors.count 28 = 1 := by
  decide +kernel

/-- The integer window test of `boxWalk_spec` is the window test. -/
theorem box_windowTest :
    inWindow (rat (boxRadius * boxRadius)) (1 / 2) = windowTest 454414489 100000000 1 2 := by
  funext n
  have h : rat (boxRadius * boxRadius) =
      rat (((454414489 : Int) : Rat) / ((100000000 : Int) : Rat)) := by decide +kernel
  rw [h, inWindow_rat 454414489 (rd := 100000000) (by decide),
    show (1 / 2 : Rat).num = 1 by decide +kernel, show (1 / 2 : Rat).den = 2 by decide +kernel]
  rfl

/-- The floors `-28` and `27` are walls for the counter `n₂`, and no other floor between `-60` and
`60` is. The walk crosses the first when it goes to `boxLow` and back, and the second in its last
step. -/
theorem box_walls :
    wallsAmong (rat (boxRadius * boxRadius)) (1 / 2) 2 (intsFrom (-60) 121) = [-28, 27] ∧
      ((List.range 265).filter fun k =>
        let m := boxFloors.getD k 0
        let m' := boxFloors.getD (k + 1) 0
        m != m' && (min m m' == -28 || min m m' == 27)) = [87, 88, 264] := by
  decide +kernel

/-- The component of `0` at `r = 1.95`, `x = 1/2`, which has 18 centers: for each counter its range
on the component, the nearest wall at floor `-3` or below, and the nearest wall at floor `3` or
above. -/
def componentRows : List ((Int × Int) × (Int × Int)) :=
  [((0, 1), (-4, 4)), ((-1, 1), (-3, 10)), ((-1, 1), (-7, 6)), ((-1, 1), (-7, 6)),
    ((-1, 1), (-3, 10))]

/-- `componentRows` holds the ranges and the walls. -/
theorem componentRows_eq :
    (List.range 5).map (fun j => wallsBeyond (rat (39 / 20 * (39 / 20))) (1 / 2) j (-3) 3 20) =
        componentRows.map (fun (_, a, b) => (some a, some b)) ∧
      let ls := ((integerLayers 1521 400 1 2 64).getD []).flatten
      ls.length = 18 ∧ (List.range 5).map (fun j => ls.foldl
        (fun (lo, hi) n => (min lo (n.getD j 0), max hi (n.getD j 0))) ((0, 0) : Int × Int)) =
          componentRows.map (·.1) := by
  decide +kernel

/-! ### Labels and places -/

/-- The five places of the point `z = -0.6` that the label `n` describes, over the denominator
`5`. -/
def longPlacesOf (n : Label) : List Zeta5 :=
  let s : Int := if weight n == 0 then 5 else -5
  (List.range 5).map fun j => Zeta5.reduce <| ((List.range 5).map fun i =>
    (if i == j then 2 else 0) - 10 * n.getD ((i + 5 - j) % 5) 0 - if i == 0 then s else 0).toArray

/-- They are the points `c + 2 (x - P(n)) ζʲ` of `TDCSGFigures.Examples.orbitNumerators`, for the
centers of the path to the leaf. -/
theorem longPlacesOf_eq : longPath.all (fun n =>
    longPlacesOf n == (List.range 5).map fun j =>
      Zeta5.ofInt 2 * (Zeta5.ofInt longX.num - Zeta5.ofInt longX.den * proj n) * zeta j +
        Zeta5.ofInt (if weight n == 0 then -5 else 5)) = true := by
  decide +kernel

/-- **The 511 places** of `z = -0.6` at `r = 2.13`: five for each of the 131 labels, and each of the
144 edges glues two of them, `5 · 131 - 144 = 511`. -/
theorem long_places :
    pointCount (longLabels.flatMap longPlacesOf) = some 511 ∧ 5 * 131 - 144 = 511 := by
  rw [longLabels, longLayers, long_layers_eq]
  decide +kernel

end TDCSGFigures.Films.Box

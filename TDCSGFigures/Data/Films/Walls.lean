/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the films of the chapter on walls

The films follow the point `z = 0.86`, with the window centre `x = 0.93` (`shortX`), and the counter
`n₂`. A *floor* is a level of that counter, a *wall* a good level (`TDCSG.Five.IsGoodLevel`).

* *A dead end*: `deadEnd`, `failedPlaces`.
* *Floors and stairs*: `shortFloors`; `shelfPlace` is an illustration.
* *Where the stairs stand*: `turnedCentre`, `combLine`.
* *The tip and the line*: `tipRe`, `cutLine`, `wander`, `steps`.
* *The walk meets a wall*: `stripEdge`, `combLine`.
* *Walls keep coming*: `circlePlace`, `startCentres`.
* *No walls left*: `rowRadii`, `rowWalls`, `farWalls`. That no floor is a wall from the critical
  radius on is `TDCSGExamples.not_isGoodLevel`.
-/

namespace TDCSGFigures.Films.Walls

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-- The squared distance of the label `n` from the window centre `x`. -/
def distSq (x : Rat) (n : Label) : QSqrt5 :=
  let q : Int := x.den
  (Zeta5.ofInt q * proj n - Zeta5.ofInt x.num).normSq * rat (1 / ((q * q : Int) : Rat))

/-! ### A dead end -/

/-- The dead end `e₀ - e₂`. -/
def deadEnd : Label := #[1, 0, -1, 0, 0]

/-- The ends of the four failed spokes: `e₀ - e₂ + eⱼ`, `j = 0, 1, 3, 4`. -/
def failedPlaces : List Label := [0, 1, 3, 4].map (shift deadEnd · 1)

/-- The dead end is at `1.0574` from the center of the window, whose rim is at `1.065`: a gap of
`0.0076`. The four failed places are at `1.969`, `1.242`, `1.178` and `1.944`. Each distance is
given between bounds `0.0001` or `0.001` apart, squared. -/
theorem deadEnd_distances :
    isBetween (10574 / 10000 * (10574 / 10000)) (10575 / 10000 * (10575 / 10000))
        (distSq shortX deadEnd) = true ∧
      radius / 2 = 1065 / 1000 ∧
      (failedPlaces.zip [1968, 1242, 1177, 1944]).all (fun (n, d) =>
        isBetween ((d : Rat) / 1000 * (d / 1000)) (((d : Rat) + 1) / 1000 * ((d + 1) / 1000))
          (distSq shortX n)) = true := by
  decide +kernel

/-! ### Floors and stairs -/

/-- The six centers with their floors, the values of the counter `n₂`. -/
def shortFloors : List (Label × Int) := shortLabels.map fun n => (n, n.getD 2 0)

/-- Five centers are on floor `0`, and one, the dead end, is on floor `-1`. One of the five edges
joins the two floors, the edge from `e₀ - e₂` to `e₀`; the others stay on floor `0`. -/
theorem shortFloors_spec :
    shortFloors.map (·.2) = [0, 0, 0, -1, 0, 0] ∧
      (shortFloors.filter (·.2 == -1)).map (·.1) = [deadEnd] ∧
      (edgesIn (windowTest 45369 10000 93 100) shortLabels).filter (·.2 == 2) = [(deadEnd, 2)] ∧
      (edgesIn (windowTest 45369 10000 93 100) shortLabels).length = 5 := by
  decide +kernel

/-- *Illustration.* The places of the six centers on the two shelves: floor `0` at height `0`, floor
`-1` at height `-1`, with `e₀` and the dead end above each other. -/
def shelfPlace : List (Label × (Rat × Rat)) :=
  shortLabels.zip [(-2, 0), (0, 0), (1, 0), (0, -1), (2, 0), (-1, 0)]

/-! ### Where the stairs stand -/

/-- The center of the label `n` in the window turned so that the arrow `ζ²` points right, with the
center of the window at `0`: `(P(n) - x) ζ⁻²`. -/
def turnedCentre (n : Label) : ZetaFrac :=
  let q : Int := shortX.den
  ⟨(Zeta5.ofInt q * proj n - Zeta5.ofInt shortX.num) * zeta 3, shortX.den⟩

/-- The stair of the walk, from `e₀ - e₂` to `e₀`, is a horizontal step of length `1` to the right
in the turned picture. Its midpoint is `0.557` to the left of the center. -/
theorem stair_turned :
    (turnedCentre #[1, 0, 0, 0, 0] - turnedCentre deadEnd).same ⟨Zeta5.ofInt 1, 1⟩ = true ∧
      (turnedCentre deadEnd).realPart + rat (1 / 2) = ⟨-207 / 400, -7 / 400⟩ ∧
      isBetween (-5567 / 10000) (-5566 / 10000) (⟨-207 / 400, -7 / 400⟩ : QSqrt5) = true := by
  decide +kernel

/-- The line number `k` of the comb of floor `m` for the counter `j`, measured from the center of
the window; the line number `0` is the one nearest to the center. -/
def combLine (x : Rat) (j : Nat) (m k : Int) : Option QSqrt5 :=
  (nearestPlace x j m).map (· + period * rat k)

/-- The table of the line nearest to the center for the counter `n₂` and the floors `-3, …, 4`:
`0.297`, `-0.130`, `-0.557`, `0.134`, `-0.293`, `0.398`, `-0.029`, `-0.456`, each to the nearest
thousandth. The spacing is `√5/2`, between `1.118` and `1.119`. -/
theorem combLine_table :
    ((intsFrom (-3) 8).zip [297, -130, -557, 134, -293, 398, -29, -456]).all (fun (m, t) =>
        (combLine shortX 2 m 0).any
          (isBetween (((t : Int) : Rat) / 1000 - 1 / 2000) ((t : Rat) / 1000 + 1 / 2000))) = true ∧
      period = ⟨0, 1 / 2⟩ ∧ isBetween (1118 / 1000) (1119 / 1000) period = true := by
  decide +kernel

/-- One floor up, the comb slides by `φ L`, which is one whole spacing `L` and `φ - 1 ≈ 0.618` of a
spacing. On the floors `-3, …, 4` the line nearest to the center moves accordingly, by `(φ - 1) L`
or by `(φ - 2) L`. -/
theorem comb_slides :
    slope = phi * period ∧ slope - period = (phi - rat 1) * period ∧
      isBetween (618 / 1000) (6181 / 10000) (phi - rat 1) = true ∧
      (intsFrom (-3) 7).all (fun m =>
        ((combLine shortX 2 m 0).bind fun s => (combLine shortX 2 (m + 1) 0).map fun s' =>
          s' - s == (phi - rat 1) * period || s' - s == (phi - rat 2) * period) == some true) =
        true := by
  decide +kernel

/-! ### The tip and the line -/

/-- The radii of the film: `1.8`, `2`, `2.1`, `2.13`. -/
def tipRadii : List Rat := [9 / 5, 2, 21 / 10, 213 / 100]

/-- The right-hand tip of the lens of the places from which one slanted step stays in the window of
squared radius `r2/4`: the real part of its corner, `cos 72° / 2 + √((r² - 1)/4 · sin² 72°)`. -/
def tipRe (r2 : QSqrt5) : Surd :=
  let c := (zeta 1).realPart
  { base := c * rat (1 / 2), roots := [(1, (r2 - rat 1) * rat (1 / 4) * (rat 1 - c * c))] }

/-- The line `κ - η` beyond which a right center is a dead end. -/
def cutLine (r2 : QSqrt5) : QSqrt5 := kappa - margin r2

/-- Whether `lo < a + √Q < hi`, for the real part `a + √Q` of a tip. -/
def tipBetween (lo hi : Rat) (s : Surd) : Bool :=
  match s.roots with
  | [(1, q)] => !sqrtLt q (rat lo - s.base) && !sqrtEq q (rat lo - s.base) &&
      sqrtLt q (rat hi - s.base)
  | _ => false

/-- The table of the film, in units of `1/10000`, each value to the nearest unit: tip and line at
the four radii. The tip is always left of the line. The line lies outside the window at `1.8` and
`2`, and inside it at `2.1` and `2.13`. -/
theorem tip_table :
    (tipRadii.zip [(8662, 9729), (9781, 10204), (10326, 10460), (10488, 10539)]).all
        (fun (r, tip, line) =>
          tipBetween ((tip : Rat) / 10000 - 1 / 20000) ((tip : Rat) / 10000 + 1 / 20000)
              (tipRe (rat (r * r))) &&
            isBetween ((line : Rat) / 10000 - 1 / 20000) ((line : Rat) / 10000 + 1 / 20000)
              (cutLine (rat (r * r))) &&
            sqrtLt ((tipRe (rat (r * r))).roots.headD (1, rat 0)).2
              (cutLine (rat (r * r)) - (tipRe (rat (r * r))).base)) = true ∧
      tipRadii.map (fun r => QSqrt.lt (cutLine (rat (r * r))) (rat (r / 2))) =
        [false, false, true, true] := by
  decide +kernel

/-- At the critical radius the tip is on the line: both are at `κ = 1/2 + √5/4`, between `1.0590`
and `1.0591`, and the margin `η` is `0`. The rim is at `√(3 + φ)/2`, between `1.0744` and
`1.0745`. -/
theorem tip_critical :
    cutLine threePlusPhi = kappa ∧ kappa = ⟨1 / 2, 1 / 4⟩ ∧ margin threePlusPhi = rat 0 ∧
      sqrtEq ((tipRe threePlusPhi).roots.headD (1, rat 0)).2
        (kappa - (tipRe threePlusPhi).base) = true ∧
      isBetween (10590 / 10000) (10591 / 10000) kappa = true ∧
      isBetween (10744 / 10000 * (10744 / 10000)) (10745 / 10000 * (10745 / 10000))
        (threePlusPhi * rat (1 / 4)) = true := by
  decide +kernel

/-- The line enters the window between the radii `2.0832` and `2.0833`: there `κ - η` passes
`r/2`. -/
theorem cutLine_enters :
    QSqrt.lt (rat (20832 / 20000)) (cutLine (rat (20832 / 10000 * (20832 / 10000)))) = true ∧
      QSqrt.lt (cutLine (rat (20833 / 10000 * (20833 / 10000)))) (rat (20833 / 20000)) = true := by
  decide +kernel

/-- The ends of the five steps from a center at `v`, measured from the center of the window:
`v - ζʲ` from a right center, `v + ζʲ` from a left one. -/
def steps (right : Bool) (v : ZetaFrac) : List ZetaFrac :=
  (List.range 5).map fun j =>
    let u := ⟨Zeta5.ofInt v.den * zeta j, v.den⟩
    if right then v - u else ⟨v.num + u.num, v.den⟩

/-- Whether the place `v` lies in the window of squared radius `r2/4`. -/
def inside (r2 : QSqrt5) (v : ZetaFrac) : Bool := QSqrt.le v.normSq (r2 * rat (1 / 4))

/-- The place `1.06`, to the right of the line at `r = 2.13`. -/
def farRight : ZetaFrac := ⟨Zeta5.ofInt 53, 50⟩

/-- At `r = 2.13` a right center at `1.06` is a dead end: only its straight step stays in the
window. A left center there has two steps that stay, along `ζ²` and `ζ³`, and both end at `0.639`
from the center of the window; its straight step leaves. -/
theorem farRight_steps :
    inside radiusSq farRight = true ∧
      isBetween (1053 / 1000) (1054 / 1000) (cutLine radiusSq) = true ∧
      (steps true farRight).map (inside radiusSq) = [true, false, false, false, false] ∧
      (steps false farRight).map (inside radiusSq) = [false, false, true, true, false] ∧
      (((steps false farRight).drop 2).take 2).all (fun v =>
        isBetween (639 / 1000 * (639 / 1000)) (640 / 1000 * (640 / 1000)) v.normSq) = true := by
  decide +kernel

/-- The places of the wandering right center of step 2, `p + 2 i q sin 72°`, given by `(p, q)`. -/
def wander : List (Rat × Rat) :=
  [(7 / 10, 3 / 10), (9 / 10, 1 / 5), (1, 1 / 10), (26 / 25, 1 / 10), (21 / 20, 1 / 20),
    (19 / 20, 0), (4 / 5, 0), (3 / 4, 0), (7 / 10, 3 / 10)]

/-- The place `p + 2 i q sin 72° = p + q (ζ - ζ⁴)` as a number of `ℚ(ζ₅)`. -/
def wanderPlace (v : Rat × Rat) : ZetaFrac :=
  ⟨Zeta5.ofInt (v.1 * 100).num + Zeta5.ofInt (v.2 * 100).num * crossing, 100⟩

/-- At `r = 2.13` every place of the wandering center is in the window, and the slanted step `-ζ`
ends in it at the first four places, outside it at the next three, and in it again at the last two.
The places are given in hundredths. -/
theorem wander_steps :
    wander.all (fun v => (v.1 * 100).den == 1 && (v.2 * 100).den == 1) = true ∧
      wander.all (fun v => inside radiusSq (wanderPlace v)) = true ∧
      wander.map (fun v => inside radiusSq (wanderPlace v - ⟨zeta 1, 1⟩)) =
        [true, true, true, true, false, false, false, true, true] := by
  decide +kernel

/-! ### The walk meets a wall -/

/-- The strip in which a stair's midpoint must lie for both its ends to be ordinary centers reaches
`L/2 - η` to each side of the center. -/
def stripEdge (r2 : QSqrt5) : QSqrt5 := period * rat (1 / 2) - margin r2

/-- At `r = 2.13` the strip ends at `0.5539` or `0.5540`. The combs of the floors `2`, `1`, `0` have
a line in it. The two lines of floor `-1` nearest to the center are at `-0.5566` and `0.5614`, both
outside: the left one is out by less than `0.003`, and inside the limit `r/2 - 1/2 = 0.565` for a
stair in the window. -/
theorem strip_floors :
    isBetween (5539 / 10000) (5540 / 10000) (stripEdge radiusSq) = true ∧
      [2, 1, 0].all (fun m => (combLine shortX 2 m 0).any
        fun s => QSqrt.lt (absQ s) (stripEdge radiusSq)) = true ∧
      (combLine shortX 2 (-1) 0).any (fun s => isBetween (-5567 / 10000) (-5566 / 10000) s &&
        isBetween 0 (3 / 1000) (absQ s - stripEdge radiusSq)) = true ∧
      (combLine shortX 2 (-1) 1).any (fun s => isBetween (5614 / 10000) (5615 / 10000) s) = true ∧
      radius / 2 - 1 / 2 = 565 / 1000 := by
  decide +kernel

/-- At `r = 1.8` the strip ends at `0.473`, and floor `-1` is a wall as well, with the same two
lines. No stair fits there: the midpoint of a stair in the window is at most `r/2 - 1/2 = 0.4` to
the side. -/
theorem strip_smaller :
    isBetween (4728 / 10000) (4730 / 10000) (stripEdge (rat (9 / 5 * (9 / 5)))) = true ∧
      isGoodLevel (rat (9 / 5 * (9 / 5))) shortX 2 (-1) = some true ∧
      (9 / 5 : Rat) / 2 - 1 / 2 = 2 / 5 := by
  decide +kernel

/-! ### Walls keep coming -/

/-- The point that is the comb of floor `m` after it is rolled up on a circle of circumference `L`:
the place of its line nearest to the center, as a part of the circumference, from `-1/2` to `1/2`.
The center of the window is at `0`, and the arc *misses the strip* is around `±1/2`. -/
def circlePlace (x : Rat) (j : Nat) (m : Int) : Option QSqrt5 :=
  (nearestPlace x j m).map (· * ⟨0, 2 / 5⟩)

/-- Half the length of the arc that the strip leaves free, `η / L`, as a part of the
circumference. -/
def arcHalf (r2 : QSqrt5) : QSqrt5 := margin r2 * ⟨0, 2 / 5⟩

/-- The radius `1.8` of the film. -/
def rollRadiusSq : QSqrt5 := rat (9 / 5 * (9 / 5))

/-- The window centre `0.87` of the film. -/
def rollX : Rat := 87 / 100

/-- From one floor to the next the point turns by `φ - 1` of the circle, up to a full turn, and a
floor among `-13, …, 9` is a wall exactly when its point lies in the arc: for the counter `n₀` these
are the floors `-10`, `-2` and `3`. -/
theorem roll_spec :
    (intsFrom (-13) 22).all (fun m =>
        ((circlePlace rollX 0 m).bind fun s => (circlePlace rollX 0 (m + 1)).map fun s' =>
          s' - s == phi - rat 1 || s' - s == phi - rat 2) == some true) = true ∧
      (intsFrom (-13) 23).all (fun m =>
        ((circlePlace rollX 0 m).map fun s =>
          QSqrt.lt (rat (1 / 2) - arcHalf rollRadiusSq) (absQ s)) ==
            isGoodLevel rollRadiusSq rollX 0 m) = true ∧
      wallsAmong rollRadiusSq rollX 0 (intsFrom (-13) 23) = [-10, -2, 3] := by
  decide +kernel

/-- The window centres of step 5: other starting positions for the same row of floors. -/
def startCentres : List Rat := [87 / 100, 0, 1 / 5, 1 / 2, 7 / 10]

/-- Their walls among the floors `-13, …, 9`. -/
theorem start_walls :
    startCentres.map (fun x => wallsAmong rollRadiusSq x 0 (intsFrom (-13) 23)) =
      [[-10, -2, 3], [-8, 0, 5], [-11, -6, 2], [-9, -4, 4, 9], [-7, 1, 6]] := by
  decide +kernel

/-- From one wall to the next it is never more than eight floors, for these window centres and the
floors `-60, …, 60`. -/
theorem start_gaps :
    startCentres.all (fun x =>
      let ws := wallsAmong rollRadiusSq x 0 (intsFrom (-60) 121)
      (ws.zip ws.tail).all fun (m, m') => m' - m ≤ 8) = true := by
  decide +kernel

/-- The arc is `2η/L` of the circle: more than one part in `6.5` and less than one in `6.4` at
`r = 1.8`; between one part in `111` and one in `110` at `r = 2.13`. -/
theorem arc_fraction :
    isBetween (2 / 13) (5 / 32) (arcHalf rollRadiusSq * rat 2) = true ∧
      isBetween (1 / 111) (1 / 110) (arcHalf radiusSq * rat 2) = true := by
  decide +kernel

/-! ### No walls left -/

/-- The radii of the film below the critical one. -/
def rowRadii : List Rat := [9 / 5, 19 / 10, 39 / 20, 2, 213 / 100, 2141 / 1000]

/-- The walls of the counter `n₂` among the floors `-13, …, 13`, at the radius `r`. -/
def rowWalls (r : Rat) : List Int := wallsAmong (rat (r * r)) shortX 2 (intsFrom (-13) 27)

/-- The rows of the film. The arc `2η/L` shrinks from each radius to the next. -/
theorem rowWalls_eq :
    rowRadii.map rowWalls = [[-9, -1, 7, 12], [-1, 7, 12], [-1, 12], [-1], [-1], []] ∧
      (rowRadii.zip rowRadii.tail).all (fun (r, r') =>
        QSqrt.lt (arcHalf (rat (r' * r'))) (arcHalf (rat (r * r)))) = true := by
  decide +kernel

/-- **The nearest walls at `r = 2.141`**: the wall `-234` below floor `0` and the wall `143` above
it. Every floor between them is no wall. At `r = 2.13` the walls between the same two floors are
`-234`, `-90`, `-1` and `143`. -/
theorem farWalls :
    wallsAmong (rat (2141 / 1000 * (2141 / 1000))) shortX 2 (intsFrom (-234) 378) = [-234, 143] ∧
      wallsAmong radiusSq shortX 2 (intsFrom (-234) 378) = [-234, -90, -1, 143] := by
  decide +kernel

/-- At the critical radius none of the floors `-60, …, 60` is a wall. -/
theorem criticalWalls :
    wallsAmong threePlusPhi shortX 2 (intsFrom (-60) 121) = [] ∧
      (intsFrom (-60) 121).all (fun m => (isGoodLevel threePlusPhi shortX 2 m).isSome) = true := by
  decide +kernel

end TDCSGFigures.Films.Walls

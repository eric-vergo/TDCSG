/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures

/-!
# Tests of the data of the figures at rest

The figures at rest are drawn from exact numbers. Each `#guard` line evaluates, when the module is
built, a relation between these numbers that a caption mentions.
-/

namespace TDCSGTests.FigureData

open PILean.Exact TDCSGFigures TDCSGFigures.Early

-- The radius line: the critical radius lies between the ticks `2` and `3`.
#guard QSqrt.lt (rat 4) threePlusPhi && QSqrt.lt threePlusPhi (rat 9)

section Chord

open TDCSGFigures.Front

-- The critical chord: `E` is on the left circle and inside the right disk, `-E` the other way
-- round, and the circles cross at `±(ζ - ζ⁴)`. The drawn radius ends on the left circle.
#guard (chordEnd - leftCentre).normSq == critical.radicand &&
  QSqrt.lt (chordEnd - rightCentre).normSq critical.radicand &&
  (-chordEnd - rightCentre).normSq == critical.radicand &&
  QSqrt.lt (-chordEnd - leftCentre).normSq critical.radicand &&
  [crossing, -crossing].all (fun z => [leftCentre, rightCentre].all fun c =>
    (z - c).normSq == critical.radicand) &&
  (spokeEnd - leftCentre).normSq == critical.radicand

-- The cuts lie between `-E` and `0`, in this order.
#guard phiInv.conj == phiInv && QSqrt.lt (rat 0) phiInv.realPart &&
  QSqrt.lt phiInv.realPart (rat 1) && firstCut == -(phiInv * chordEnd) &&
  secondCut == -(phiInv * phiInv * phiInv * chordEnd)

end Chord

section Lift

open TDCSGFigures.Lift

-- The unit steps: those to `1`, `ζ` and `ζ⁴` end in the window, `ζ` and `ζ⁴` with a small margin.
#guard activeSteps == [0, 1, 4] && windowDistSq (zeta 1) == windowDistSq (zeta 4) &&
  QSqrt.lt (windowDistSq (zeta 1)) halfRadiusSq &&
  QSqrt.lt (halfRadiusSq - windowDistSq (zeta 1)) (rat (1 / 100)) &&
  QSqrt.lt halfRadiusSq (windowDistSq (zeta 2)) && inWindow radiusSq centreX zeroLabel

end Lift

-- The plot of the phases: the floors drawn as walls.
#guard Levels.goodInGap == [-2] && Levels.walls == [-10, 3] && Levels.notGood.length == 20

/-- The titles of the items of a figure, in drawing order. -/
def titles (fig : PILean.Plane.Figure) : List String :=
  fig.items.toList.map fun
    | .shape _ _ info => info.title
    | .group _ info => info.title

-- The line of the radii shows the axis, the two halves and the critical radius `R` in each half.
#guard (titles radiusThreshold).filter (· != "") ==
  ["the axis of the radius r", "the radii r < R, at which GG₅(r) is finite",
    "the radii r ≥ R, at which GG₅(r) is infinite", "R, not a radius of the finite half",
    "R, a radius of the infinite half"]

end TDCSGTests.FigureData

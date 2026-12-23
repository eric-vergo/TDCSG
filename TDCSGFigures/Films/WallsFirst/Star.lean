/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Walls.WalkMeetsWall

/-!
# The six centers of the short walk

The films 4.1 to 4.3 start with the same picture: the window of the short walk (`r = 2.13`, window
centre `0.93`) with its six centers and the five steps between them, a star about `e₀`. The origin
is the center of the window.

## Main definitions

* `starPlace`: the place of a center in the window.
* `starEdges`, `starMarks`: the five steps and the six centers.
-/

namespace TDCSGFigures.Films.WallsFirst

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples
open TDCSGFigures.Films.Walls (centerMark middleLabel)

/-- The place of the center of the label `n`, measured from the center of the window: `P(n) - x`. -/
def starPlace (n : Label) : Pt :=
  let q : Int := shortX.den
  place ⟨Zeta5.ofInt q * proj n - Zeta5.ofInt shortX.num, shortX.den⟩

/-- The five centers around `e₀`, each with its number in `shortLabels`. -/
def outerLabels : List (Label × Nat) := shortLabels.zipIdx.filter (·.1 != middleLabel)

/-- A step of the star: a line that is there from the start. -/
def starEdge (a b : Pt) : Elem Num := segment (.pt a) (.pt b) |>.width (6 / 5)

/-- The five steps between `e₀` and the centers around it. The step of the center number `i` is the
object `edge-i`. -/
def starEdges : List (Elem Num) :=
  outerLabels.map fun (n, i) => starEdge (starPlace middleLabel) (starPlace n)
    |>.named s!"edge{i}"

/-- The six centers with the marks of their kinds. The center number `i` is the object `pre-c-i`. -/
def starMarks (pre : String := "") : List (Elem Num) :=
  shortLabels.zipIdx.map fun (n, i) => centerMark n (starPlace n) |>.named s!"{pre}c{i}"

/-- A line of the walker's way, or a stair: a step in the color that the eye is to follow. -/
def boldStep (a b : Pt) : Elem Num :=
  segment (.pt a) (.pt b) |>.stroke (ink focusRole) |>.width 3

/-- The names of the steps and of the centers of the star. -/
def starNames : List String :=
  (outerLabels.map fun (_, i) => s!"edge{i}") ++
    (List.range shortLabels.length).map fun i => s!"c{i}"

end TDCSGFigures.Films.WallsFirst

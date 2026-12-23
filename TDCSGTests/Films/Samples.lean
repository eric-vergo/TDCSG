/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Samples
import TDCSGTests.Films.Steps

/-!
# The samples of the common style of the films

The steps of each sample pass the check of the films, and what the helpers of the style make is where
their description says.
-/

namespace TDCSGTests.Films.Samples

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene TDCSGFigures.Films
open TDCSGFigures.Films.Samples

#guard filmErrors samples == []

-- The unit vectors that the films look up are those that PILean computes, and the other turns have none.
#guard (List.range 90).all fun k =>
  let t : Rat := ((k : Rat) - 40) / 60
  instScalarNum.unit? t == RealCyc.unit? t

/-- The inset of `insetSample`. -/
def glass : Inset := closeUp samplesFrame "glass" (43 / 50, 0) (4 / 5) (1 / 50, 1 / 50) (8 / 25, 8 / 25)

-- An inset of three tenths of the height of the picture that shows 0.8 of 5 units.
#guard enlargement samplesFrame glass == 15 / 8
-- Altered: an inset with a name that the film has for an object.
#guard stepErrors { insetSample with insets := [{ glass with name := "left" }] } != []

/-- The place of the point after the turns of `threeTurns`. -/
def afterTurns : Pt :=
  threeTurns.foldl (fun p (c, q) =>
    let u := (Scalar.unit? q : Option Pt).getD middle
    let w := vsub p c
    vadd c (w.1 * u.1 - w.2 * u.2, w.1 * u.2 + w.2 * u.1)) (spot (43 / 50) 0)

/-- The center of the view of a scene at a time, when it is a number of the field. -/
def viewCenter (s : Scene Num) (t : Rat) : Pt :=
  let ((a, b), (c, d)) := (s.at t).view.getD (middle, middle)
  (num (1 / 2) * (a + c), num (1 / 2) * (b + d))

/-- Whether two points differ by less than `2⁻²⁰` in each coordinate. -/
def close (p q : Pt) : Bool :=
  [p.1 - q.1, q.1 - p.1, p.2 - q.2, q.2 - p.2].all fun x => klt x (num (1 / 2 ^ 20))

/-- The time of a pause point. -/
def timeOf (s : Scene Num) (name : String) : Rat :=
  ((s.pauses.find? (·.1 == name)).map (·.2.1)).getD 0

-- The view is at the point after the turns. Altered: it is not where the point was before them.
#guard close (viewCenter viewSample (timeOf viewSample "turns")) afterTurns
#guard !close (viewCenter viewSample (timeOf viewSample "turns")) (spot (43 / 50) 0)

end TDCSGTests.Films.Samples

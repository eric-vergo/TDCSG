/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Boxed
import TDCSGTests.Films.Steps

/-!
# The films of the chapter "Boxed in": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered" changes
one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.Boxed

open PILean PILean.Exact PILean.Picture.Vec PILean.Scene TDCSGFigures TDCSGFigures.Films
open TDCSGFigures.Films.Boxed TDCSGFigures.Films.Box TDCSGFigures.Examples

/-! ### The steps -/

#guard filmErrors Boxed.films == []
#guard Room.runningOutOfRoom.pauses.map (·.1) ==
  ["start", "one", "down", "deadEnd", "back", "every", "none", "walls", "two"]
#guard TheBox.theBox.pauses.map (·.1) ==
  ["between", "below", "above", "neither", "smaller", "five", "choice", "all", "finite"]

/-! ### The turned window and the rows -/

/-- Whether the point is in the window about `0` for disks of the radius `r`. -/
def isInWindow (r : Rat) (p : Pt) : Bool := !klt (num (r * r / 4)) (vnormSq p)

/-- Whether the step from `n` to `m` goes in the window along the arrow of the counter that it
changes, up the arrow if it raises the counter and against it if not. -/
def followsArrow (x : Rat) (arrow : Nat → Pt) (n m : Label) : Bool :=
  (counterMove n m).any fun (j, k) =>
    vsub (turnedUp x m) (turnedUp x n) == vsmul (num k) (arrow j)

/-- The steps of a walk. -/
def stepsOf (walk : List Label) : List (Label × Label) := walk.zip walk.tail

#guard arrowUp 2 == spot 0 1
#guard (stepsOf longPath).all fun (n, m) => followsArrow longX arrowUp n m
#guard (stepsOf TheBox.shortWalk).all fun (n, m) => followsArrow TheBox.boxX arrowUp n m
-- Altered: each arrow under the row of the next counter.
#guard (stepsOf longPath).all fun (n, m) => !followsArrow longX (fun j => arrowUp (j + 1)) n m

/-! ### Running out of room -/

-- The layers are those of the data, and the film has a clip for each of them.
#guard Room.reached == longLayers && Room.reached.length == Room.layerCount
#guard Room.reachedBy 23 == 131 && Room.reachedBy 22 == 129
#guard ((List.range Room.layerCount).tail.map fun k =>
  (Room.joining (Room.reached.getD (k - 1) []) (Room.reached.getD k [])).length).sum == 144
-- Every center is drawn in the window. Altered: in the window of slightly smaller disks one is not.
#guard longLabels.all fun n => isInWindow radius (turnedUp longX n)
#guard !longLabels.all fun n => isInWindow (212 / 100) (turnedUp longX n)

-- The walk of the film counts 14 steps, and after 13 of them the third counter is on the floor `-4`.
#guard (stepsOf longPath).length == 14 && longPath[13]? == some Room.beforeLeaf
#guard Room.beforeLeaf.getD 2 0 == -4 && longLeaf.getD 2 0 == -5
#guard turnedUp longX Room.beforeLeaf == vadd (turnedUp longX longLeaf) (spot 0 1)

/-- Whether all steps that the film draws as failing from `n` end outside the window. -/
def failsOutside (r : Rat) (n : Label) : Bool :=
  (Room.leaving n).all fun m => !isInWindow r (turnedUp longX m)

-- The dead end has four of them, and the two centers of the last layer have four each.
#guard (Room.leaving longLeaf).length == 4 && failsOutside radius longLeaf
#guard (longLayers.getD 23 []).map (fun n => (Room.leaving n).length) == [4, 4]
#guard (longLayers.getD 23 []).all (failsOutside radius)
-- Altered: much larger disks would keep some of these steps.
#guard !failsOutside 3 longLeaf

/-- The floors that the film shows as taken by the counter `j`. -/
def takenBy (j : Nat) : List Int := (Room.newFloors.flatten.filter (·.1 == j)).map (·.2)

/-- Whether the taken floors are all floors of the range of each counter, all of them drawn, and none
is below the lower wall or above the floor over the upper one. -/
def staysBetween (walls : List ((Int × Int) × (Int × Int))) : Bool :=
  walls.length == 5 && walls.zipIdx.all fun (((lo, hi), (a, b)), j) =>
    (takenBy j).length == (intsFrom lo (hi - lo + 1).toNat).length &&
      (takenBy j).all fun m => lo ≤ m && m ≤ hi && a ≤ m && m ≤ b + 1 &&
        Room.drawnFloors.1 ≤ m && m ≤ Room.drawnFloors.2

#guard staysBetween rangeWalls
-- Altered: a wall at the floor `-4` of the first counter, which goes down to `-6`.
#guard !staysBetween (((-6, 1), (-4, 2)) :: rangeWalls.tail)

-- The two green stairs are the two steps at a wall. Altered: the step before the dead end is none.
#guard Room.wallSteps.map (fun (n, m) => (n, (counterMove n m).map (·.1))) ==
  (goodCrossings radiusSq longX longLabels).map fun (n, j) => (n, some j)
#guard !(goodCrossings radiusSq longX longLabels).any (·.1 == longPath.getD 12 #[])

/-! ### The box -/

-- The line of the long walk: its steps, and the floors at its turning points.
#guard boxWalk.length == TheBox.highStep + 1
#guard [0, TheBox.lowStep, TheBox.highStep - 1, TheBox.highStep].map (boxFloors.getD · 0) ==
  [0, -28, 27, 28]
-- The step back is the only step from the dead end above, and it goes to the floor of the wall.
#guard TheBox.floors.length == TheBox.highStep + 2 &&
  TheBox.floors.getD (TheBox.highStep + 1) 0 == 27
#guard neighboursIn (windowTest 454414489 100000000 1 2) boxHigh ==
  (boxWalk[TheBox.highStep - 1]?).toList
-- Altered: one step earlier the walk is not at the wall below.
#guard boxFloors.getD (TheBox.lowStep - 1) 0 != -28

/-- The greatest distance, in floors, between the walk and the straight line between its places after
`k` and `k'` steps, along which the mark goes. -/
def awayFromStraight (k k' : Nat) : Rat :=
  ((List.range (k' - k + 1)).map fun (i : Nat) =>
    let straight := (boxFloors.getD k 0 : Rat) +
      (boxFloors.getD k' 0 - boxFloors.getD k 0 : Int) * (i : Rat) / ((k' - k : Nat) : Rat)
    let d := boxFloors.getD (k + i) 0 - straight
    max d (-d)).foldl max 0

#guard awayFromStraight 0 TheBox.lowStep < 2 &&
  awayFromStraight TheBox.lowStep (TheBox.highStep - 1) < 2
-- Altered: past the turning point.
#guard 20 < awayFromStraight 0 TheBox.highStep

/-- Whether the inset shows the place `p`. -/
def isShown (i : Inset) (p : Pt) : Bool :=
  let c := i.source.center
  let h := i.source.height / 2
  let w := h * i.source.aspect
  klt (num (c.1 - w)) p.1 && klt p.1 (num (c.1 + w)) && klt (num (c.2 - h)) p.2 &&
    klt p.2 (num (c.2 + h))

-- Each inset shows the place of the walk with both edges of the wall. Altered: not the other wall.
#guard (TheBox.theBox.insets.zip [(TheBox.lowStep, -28), (TheBox.highStep, 27)]).all
  fun (i, (k, m)) => [m, m + 1].all fun m => isShown i (TheBox.graphAt k m)
#guard (TheBox.theBox.insets.zip [(TheBox.lowStep, 27), (TheBox.highStep, -28)]).all
  fun (i, (k, m)) => !isShown i (TheBox.graphAt k m)

-- The inset at the wall above shows the step back too.
#guard TheBox.theBox.insets.getLast?.any (isShown · (TheBox.walkAt (TheBox.highStep + 1)))

/-- The walls from floor `-2` to floor `2` at the radius `r`, for each counter. -/
def innerWalls (r : Rat) : List (List Int) :=
  (List.range 5).map fun j => wallsAmong (rat (r * r)) TheBox.boxX j (intsFrom (-2) 5)

-- The figure caption names all walls between those that the rows show. Altered: larger disks.
#guard innerWalls TheBox.smallRadius == [[], [2], [], [], [2]]
#guard innerWalls boxRadius != [[], [2], [], [], [2]]

-- The three centers shown one by one are different, and each is one of the 18.
#guard allDistinct TheBox.shown && TheBox.shown.all TheBox.centers.contains

-- The 18 centers of the smaller disks, in the window, with a floor between the walls in every row.
#guard some (TheBox.centers) ==
  (layers (rat (TheBox.smallRadius * TheBox.smallRadius)) TheBox.boxX).map List.flatten
#guard TheBox.centers.length == 18 &&
  TheBox.centers.all fun n => isInWindow TheBox.smallRadius (turnedUp TheBox.boxX n)

/-- Whether the label is one choice among the open floors of every row. -/
def isChoice (n : Label) : Bool :=
  (List.range 5).all fun j =>
    let (lo, hi) := TheBox.openFloors j
    lo ≤ n.getD j 0 && n.getD j 0 ≤ hi

#guard TheBox.centers.all isChoice
-- Altered: a label with the first counter one floor too high.
#guard !isChoice #[6, 0, 0, 0, 0]

-- The walk of five steps goes through centers and changes each counter once, by one.
#guard TheBox.shortWalk.all TheBox.centers.contains
#guard (counterMoves TheBox.shortWalk).map (·.map (·.1)) == [some 4, some 3, some 2, some 1, some 0]
#guard TheBox.picked == #[1, -1, 1, -1, 1] &&
  TheBox.labelWord TheBox.picked == "$(1,\\,-1,\\,1,\\,-1,\\,1)$"

-- The number of choices.
#guard TheBox.allChoices == 10 * 15 ^ 4 && TheBox.grouped TheBox.allChoices == "506\\,250"
#guard TheBox.product == "$10 \\cdot 15 \\cdot 15 \\cdot 15 \\cdot 15$"

end TDCSGTests.Films.Boxed

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.WallsLast.RollUp

/-!
# The film "Walls keep coming"

The counter `n₀` at `r = 1.8`, with the window center `x = 0.87`. The lines of the floor `0` meet
the middle line of the window in points one spacing apart. The line is rolled up on a circle, where
these points are one point and the strip leaves an arc free. A floor up turns the point by `φ - 1`
of the circle, and a floor is a wall exactly when its point is in the arc (`roll_spec`).

Beside the circle stand the floors as a tower, first `-13, …, 13`, then `-60, …, 60`. At the end the
marks turn as a whole, which is what another place `x` does to them.

## Main definitions

* `wallsKeepComing`: the film.
-/

namespace TDCSGFigures.Films.WallsLast

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Films.Walls

/-- The place on the circle of the floor `m`. -/
def rollPlace (m : Int) : Rat := placeOn rollX 0 m

/-- The place on the circle of the floor `0`. -/
def firstPlaceOn : Rat := rollPlace 0

/-- Half of the free arc at `r = 1.8`. -/
def rollArc : Rat := arcPart rollRadiusSq

/-- The turn from one floor to the next, `φ - 1`, rounded. -/
def floorTurn : Rat := rational (phi - rat 1)

/-- The walls among the floors from `-n` to `n`, for the window center `x`. -/
def rollWalls (x : Rat) (n : Nat) : List Int :=
  wallsAmong rollRadiusSq x 0 (intsFrom (-n) (2 * n + 1))

/-- The walls among the floors `-13, …, 13`. -/
def nearWalls : List Int := rollWalls rollX 13

/-- The highest floor that the lowered tower shows. -/
def farReach : Nat := 60

/-- The other window centers of the last step. -/
def otherStarts : List Rat := [1 / 2, 0]

/-- The turn of the marks when the window center goes from `x` to `y`. -/
def startTurn (x y : Rat) : Rat := rational (rat (x - y) * ⟨0, 2 / 5⟩)

/-- Two walls with seven other floors between them, for each window center of the film. -/
def longGaps : List (Int × Int) := [(24, 32), (17, 25), (26, 34)]

/-! ### The objects -/

/-- The radius of the window at `r = 1.8`. -/
def rollRim : Rat := 9 / 10

/-- Half the width of the strip, as a part of the spacing. -/
def rollStrip : Rat := 1 / 2 - rollArc

/-- The window with the strip and the lines of the floor `0`. -/
def openingStage : List (Elem Num) :=
  let x := num (rollStrip * spacing)
  let round : Path (Coord Num) := .disk (.pt middle) (num rollRim)
  [ region (polygon [.pt (-x, num (-1)), .pt (x, num (-1)), .pt (x, num 1), .pt (-x, num 1)])
      (ink focusRole) (1 / 6) |>.clip round |>.named "band",
    tag (spot 0 (7 / 10)) "strip" .center (ink focusRole) |>.named "bandWord",
    scope ((intsFrom (-1) 3).map fun (k : Int) =>
      let p := num ((rollPlace 0 + k) * spacing)
      segment (.pt (p, num (-1))) (.pt (p, num 1)) |>.width (8 / 5)) |>.clip round |>.named "lines",
    windowCircle middle (num rollRim) |>.named "window",
    tag (spot 1 (4 / 5)) "lines of" .west |>.named "linesWord",
    tag (spot 1 (31 / 50)) "floor $0$" .west |>.named "linesFloor",
    tag (spot 0 (-23 / 20)) "window" .center (ink windowRole) |>.named "windowWord" ]

/-- What follows the part `b` to which the line is rolled up. -/
def rollDerived : List ((String → Rat) → Elem Num) :=
  [ fun v => shown (v "line") (fun _ => [tape (v "b"), tapeStrip (v "b") rollStrip])
      |>.onLayer .background,
    fun v => shown (v "points") fun _ =>
      [tapePoints (v "b") firstPlaceOn [-2, -1, 0, 1, 2]],
    fun v => shown (v "count") fun _ =>
      [decimal "floors" "n" (spot (-17 / 50) 0) 0 "" " floors" .ink v] ]

/-- The floors that come together when the tower is lowered: `±14, ±15`, then `±16, …, ±18`, and so
on by threes up to `±60`. -/
def lateFloors : List (List Int) :=
  (List.range 16).map fun (i : Nat) =>
    ((intsFrom (13 + 3 * i) 3).filter (13 < ·)).flatMap fun m => [m, -m]

/-- The marks of the floors from `-60` to `60` on the circle. -/
def rollMarks : Elem Num :=
  scope ((intsFrom (-13) 27).map (fun m => floorMark (rollPlace m) |>.named s!"mark{m}") ++
    lateFloors.zipIdx.map (fun (ms, i) => floorTicks (ms.map rollPlace) |>.named s!"late{i}"))
    |>.named "marks"

/-- The walls that come when the tower is lowered. -/
def farWalls0 : List Int := (rollWalls rollX farReach).filter (13 < ·.natAbs)

/-- The numbers `10` and `11` are farther apart on the circle than their marks. -/
def numberAside (m : Int) : Rat := if m = -10 then 1 / 125 else if m = 11 then -1 / 125 else 0

/-- The floors and the walls of the tower. -/
def rollTower : List (Elem Num) :=
  [ scope towerFrame |>.named "frame",
    scope (towerShelves :: nearWalls.map fun m => wallBar reach m |>.named s!"wall{m}")
      |>.named "tower",
    scope (lateFloors.zipIdx.map fun (ms, i) =>
      wallBars farReach (ms.filter farWalls0.contains) |>.named s!"late{i}")
      |>.named "walls0" ] ++
  otherStarts.zipIdx.map (fun (x, i) =>
    wallBars farReach (rollWalls x farReach) |>.named s!"walls{i + 1}") ++
  nearWalls.map (fun m => floorTag reach m (ink goodRole) |>.named s!"name{m}") ++
  [ scope [floorTag reach 13, floorTag reach (-13)] |>.named "ends13",
    scope [floorTag farReach 60, floorTag farReach (-60)] |>.named "ends60",
    floorTag reach 0 |>.named "name0" ] ++
  -- a bracket from wall to wall, with the seven floors between them as faint lines
  longGaps.zipIdx.map (fun ((lo, hi), i) =>
    let x := towerRight + 3 / 25
    let a := shelfAt farReach lo
    let b := shelfAt farReach hi
    scope [ polyline [.pt (spot (x - 3 / 50) a), .pt (spot x a), .pt (spot x b),
              .pt (spot (x - 3 / 50) b)] |>.width (6 / 5),
            shelfLines farReach (intsFrom (lo + 1) 7) .faint (1 / 2),
            tag (spot (x + 2 / 25) ((a + b) / 2)) "8" .west ] |>.named s!"gap{i}")

/-- The point that goes around the circle, in the look of `point`, drawn as disks of the plane. Such
a disk turns with its center, which the writer of the page follows as one turn; the way of a mark
of a fixed size is followed by samples, which takes far longer. -/
def traveler (p : Pt) : Elem Num :=
  scope
    [ region (disk (.pt p) (num (12 * pagePoint))) (ink focusRole) (3 / 10),
      disk (.pt p) (num (32 / 5 * pagePoint)) |>.paint (.flat .ink true) |>.stroke .page
        |>.width 1 ]

/-- The hand from the middle of the circle to the point of the floor `0`, with the point, and the
number of that floor beside it. -/
def rollHand : List (Elem Num) :=
  [ segment (.pt middle) (.pt (onCircle (rollPlace 0))) |>.width (6 / 5) |>.named "hand",
    traveler (onCircle (rollPlace 0)) |>.named "walker",
    tag (onCircle (rollPlace 0) (ringRadius + 1 / 4)) "0" |>.named "zero",
    point (spot ((towerLeft + towerRight) / 2) 0) |>.named "climber" ]

/-! ### The moves -/

/-- The point goes from the floor `m` to the floor `m + up`, on the circle by the turn `t` and in
the tower, in the time `d`. The mark of the new floor stays there, and a wall is drawn as one. -/
def goFloor (m up : Int) (t : Rat) (d : Rat) : Clip Num :=
  let to := m + up
  seq [ allIn d [turnAbout "hand" middle t, turnAbout "walker" middle t,
          slide "climber" (spot 0 (shelfAt reach up))],
        appear s!"marks.mark{to}",
        if nearWalls.contains to then
          allIn (3 / 5) [create s!"tower.wall{to}", fadeIn s!"name{to}", fadeIn s!"number{to}"]
        else wait (1 / 10) ]

/-- The point goes back from the floor `m` to the floor `0`, the short way on the circle. -/
def goBack (m : Int) : Clip Num :=
  let t := rollPlace 0 - rollPlace m
  allIn 1 [turnAbout "hand" middle t, turnAbout "walker" middle t,
    slide "climber" (spot 0 (-shelfAt reach m))]

/-- The number of the window center `i` of the last step comes: its walls and its long gap. -/
def startAt (i : Nat) (x y : Rat) (out : List String) : Clip Num :=
  let t := startTurn x y
  seq [ together ((s!"gap{i - 1}" :: out).map fadeOut),
        allIn (8 / 5) [turnAbout "marks" middle t, turnAbout "walker" middle t,
          turnAbout "zero" middle t],
        fadeIn s!"walls{i}", fadeIn s!"gap{i}", wait 1 ]

/-- **Walls keep coming.** -/
def wallsKeepComing : Scene Num := withPoster (name := "floors")
  { title := "Walls keep coming"
    description := "The horizontal line through a window carries evenly spaced points and is \
      rolled up on a circle, where they are one point. The strip covers the circle except for an \
      arc at the top. Beside the circle the floors stand as a tower. From floor to floor the point \
      turns by the same part of the circle, and the floors whose points are in the arc are walls."
    width := filmWidth
    frame := lineFrame
    trackers := [("b", 0), ("line", 0), ("points", 0), ("count", 0), ("n", 27)]
    stage := openingStage ++
      [ ring |>.named "ring", freeArc rollArc |>.named "arc",
        tag (spot 0 (ringRadius + 23 / 50)) "outside the strip" .center (ink goodRole)
          |>.named "arcWord",
        tag (spot 0 (-ringRadius + 17 / 100)) "strip" .center (ink focusRole)
          |>.named "stripWord" ] ++
      rollTower ++ [rollMarks] ++
      nearWalls.map (fun m =>
        scope (wallMark (rollPlace m) m (numberAside m)) |>.named s!"number{m}") ++
      rollHand
    derived := rollDerived.map tracking
    play :=
      [ beat "points" "The lines of one floor cross the middle of the window. The crossing points \
            are 1.118 apart."
          [ together [create "lines", fadeIn "linesWord", fadeIn "linesFloor"],
            allIn 1 [set "line" 1], allIn showTime [set "points" 1] ],
        beat "roll" "Roll this line up on a circle that is 1.118 around. All its points become \
            one point."
          [ together (["window", "windowWord", "band", "bandWord", "lines",
              "linesWord", "linesFloor"].map fadeOut),
            set "b" 1 |>.during 5 ],
        beat "arc" "The strip is rolled up too. It covers the whole circle except this arc."
          [ fadeIn "stripWord", create "arc", fadeIn "arcWord",
            together [appear "ring", set "line" 0 |>.during (1 / 10)] ],
        beat "up" "One floor up, the point moves on by 0.618 of the circle. On floor 3 it lands in \
            the arc: floor 3 is a wall."
          [ together [lookBack rollFrame 1, fadeOut "stripWord"],
            together (["frame", "tower.shelves", "ends13", "name0", "climber", "walker", "hand"].map
              fadeIn),
            together [appear "marks.mark0", set "points" 0 |>.during (1 / 5)],
            goFloor 0 1 floorTurn moveTime, wait (2 / 5),
            goFloor 1 1 floorTurn moveTime, wait (2 / 5),
            goFloor 2 1 floorTurn moveTime ],
        beat "floors" "Thirteen floors up and thirteen down. The walls are the floors −10, −2, 3 \
            and 11."
          ((intsFrom 3 10).map (goFloor · 1 floorTurn (2 / 5)) ++ [goBack 13] ++
            (intsFrom 0 13).map (fun m => goFloor (-m) (-1) (-floorTurn) (2 / 5))),
        beat "many" "The part 0.618… is irrational. The point is never twice in one place, and it \
            comes back to the arc again and again."
          [ goBack (-13),
            together (["hand", "climber", "ends13", "arcWord"].map fadeOut ++
              nearWalls.flatMap fun m => [fadeOut s!"name{m}", fadeOut s!"number{m}"]),
            allIn moveTime [lowerTo "tower" farReach, fadeOut "tower.shelves"],
            allIn showTime [fadeIn "ends60", fadeIn "zero", set "count" 1],
            together
              [ count "n" 121 (24 / 5),
                seq ((List.range 16).map fun i =>
                  seq [wait (3 / 10), appear s!"marks.late{i}", appear s!"walls0.late{i}"]) ] ],
        beat "start" "Start anywhere, and other floors are walls. But at $r = 1.8$, \
            among any 8 floors in a row, one is a wall."
          [ allIn showTime [set "count" 0, fadeIn "gap0"], wait 1,
            startAt 1 rollX (1 / 2) ("walls0" :: nearWalls.map (s!"tower.wall{·}")),
            startAt 2 (1 / 2) 0 ["walls1"] ] ] }

end TDCSGFigures.Films.WallsLast

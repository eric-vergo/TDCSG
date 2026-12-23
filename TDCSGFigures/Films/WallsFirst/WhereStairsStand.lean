/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.WallsFirst.Star

/-!
# The film "Where the stairs stand"

The window of the short walk turns until the arrow of the counter `n₂` points right. The midpoint of
the stair from `e₀ - e₂` to `e₀` is then `0.557` to the left of the window's center
(`stair_turned`). The midpoints of all stairs up from floor `-1` lie on vertical lines `√5/2` apart,
and one floor up the lines have slid by `(φ - 1) √5/2` (`combLine_table`, `comb_slides`).

The turn, the stairs, the lines and the slides are exact. The stairs of the picture are those of the
labels `moreStairs`, a choice among infinitely many.

## Main definitions

* `whereStairsStand`: the film.
-/

namespace TDCSGFigures.Films.WallsFirst

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples
open TDCSGFigures.Films.Walls (middleLabel deadEnd turnedPlace floorWord combAt rim stairMiddle)

/-- The height of the axis under the window, on which the lines stand. -/
def axisY : Rat := -13 / 10

/-- The upper end of the lines. -/
def topY : Rat := 23 / 20

/-- The numbers of the lines that are in the picture on some floor. -/
def lineNumbers : List Int := intsFrom (-5) 8

/-- A line of a comb at `x`, from the height `lo` to the height `hi`. -/
def tooth (x : Num) (lo hi : Rat) : Elem Num :=
  segment (.pt (x, num lo)) (.pt (x, num hi)) |>.stroke (ink focusRole) |>.width 2

/-- The way of the lines from one floor to the next, `(φ - 1) √5/2`. -/
def slideStep : Num := ofSqrt5 ((phi - rat 1) * period)

/-- Left centers on floor `-1`, from each of which a stair goes up: with the walk's own stair, three
on each of the four lines. -/
def moreStairs : List Label :=
  [ #[2, -1, -1, 1, -1], #[0, 1, -1, -1, 1], #[1, 0, -1, 1, -1], #[0, 1, -1, 0, 0],
    #[-1, 1, -1, 0, 1], #[0, 1, -1, 1, -1], #[1, 0, -1, 2, -2], #[-1, 2, -1, 0, 0],
    #[2, -1, -1, 0, 0], #[1, 0, -1, -1, 1], #[0, 0, -1, -1, 2] ]

/-- The midpoint of the stair up from the center `n`, in the turned window. -/
def midpointOf (n : Label) : Pt := vadd (turnedPlace n) (spot (1 / 2) 0)

/-- The stair of the walk as an arrow along `ζ²`. Its tip ends at the edge of the mark of `e₀`. -/
def stairArrow : Elem Num :=
  arrow (.pt (starPlace deadEnd))
      (.pt (vadd (starPlace deadEnd) (vsmul (num (47 / 50)) (arrow5 2))))
      { kind := .stealth, length := some 11, width := some 10 }
    |>.stroke (ink focusRole) |>.width 3

/-- The mark of a midpoint. -/
def midMark (p : Pt) : Elem Num := marker p .circle 7 (ink focusRole)

/-- A stair up from the center `n` in the turned window, with its ends and its midpoint. -/
def smallStair (n : Label) : List (Elem Num) :=
  let a := turnedPlace n
  let b := vadd a (spot 1 0)
  [ segment (.pt a) (.pt b) |>.width (6 / 5), marker a .circle 6 (ink leftRole),
    marker b .rect 6 (ink rightRole) ]

/-- A measured length between `x` and `y` at the height `h`, with its words above it. -/
def measure (x y : Num) (h : Rat) (words : String) : Elem Num :=
  let tick := fun (t : Num) => segment (.pt (t, num (h - 1 / 25))) (.pt (t, num (h + 1 / 25)))
  scope
    [ segment (.pt (x, num h)) (.pt (y, num h)), tick x, tick y,
      tag ((x + y) * num (1 / 2), num (h + 7 / 100)) words .south ]

/-- The floors of the film. -/
def filmFloors : List Int := [-1, 0, 1, 2, 3]

/-- The place of the word for the floor while the lines are tall. -/
def wordPlace : Pt := spot (-179 / 100) (33 / 25)

/-- The height of the row of the floor `m`. -/
def rowY (m : Int) : Rat := axisY + (m + 1 : Int) / 2

/-- Half the width of a row. -/
def rowHalf : Rat := 17 / 10

/-- The numbers of the lines of the floor `m` that its row shows. -/
def rowNumbers (m : Int) : List Int :=
  lineNumbers.filter fun k => klt (combAt m k) (num rowHalf) && klt (-combAt m k) (num rowHalf)

/-- The height of the teeth in a row. -/
def toothHeight : Rat := 7 / 20

/-- The base of the row of the floor `m`. -/
def rowBase (m : Int) : Elem Num :=
  segment (.pt (spot (-rowHalf) (rowY m))) (.pt (spot rowHalf (rowY m))) |>.faint |>.width (6 / 5)

/-- The place of the name of the row of the floor `m`. -/
def rowWord (m : Int) : Pt := spot (-rowHalf - 9 / 100) (rowY m + 7 / 50)

/-- The rows of the floors below the last one: the objects `base-m`, `row-m` and `rowName-m`. -/
def lowerRows : List (Elem Num) :=
  (filmFloors.filter (· != 3)).flatMap fun m =>
    [ scope ((rowNumbers m).map fun k => tooth (combAt m k) (rowY m) (rowY m + toothHeight))
        |>.named s!"row{m}",
      rowBase m |>.named s!"base{m}",
      tag (rowWord m) (floorWord m) .east |>.named s!"rowName{m}" ]

/-- All lines slide to those of the next floor, and the word for the floor changes. -/
def upTo (m : Int) : Clip Num :=
  together (lineNumbers.map (fun k => slide s!"line{k}" (slideStep, 0) |>.during moveTime) ++
    [ seq [ fadeOut s!"floor{m - 1}" |>.during (moveTime / 2),
        fadeIn s!"floor{m}" |>.during (moveTime / 2) ] ])

/-- The objects of the star that the film turns, without the stair. -/
def turnedNames : List String := starNames.filter (· != s!"edge{shortLabels.idxOf deadEnd}")

/-- **Where the stairs stand.** -/
def whereStairsStand : Scene Num := withPoster (name := "comb")
  { title := "Where the stairs stand"
    description := "A circular window with six centers turns until one of its steps, the stair, is \
      horizontal. The midpoint of the stair is to the left of the window's center. More stairs \
      appear, and all their midpoints lie on evenly spaced vertical lines. Floor by floor the \
      lines slide to the right by the same amount. At the end five rows of short lines, one for \
      each floor, stand above each other."
    width := filmWidth
    frame := { center := (-1 / 10, -1 / 25), height := 333 / 100, aspect := 470 / 333 }
    stage :=
      [ segment (.pt (spot 0 topY)) (.pt (spot 0 axisY)) |>.faint.dashed |>.named "centerLine",
        tag (spot 0 (axisY - 1 / 10)) "window's center" .north (ink quietRole) |>.named "centerWord",
        windowCircle middle rim |>.named "window",
        segment (.pt (spot (-47 / 20) axisY)) (.pt (spot (47 / 20) axisY)) |>.faint |>.width (6 / 5)
          |>.named "axis",
        tooth (combAt (-1) 0) axisY topY |>.stroke .faint |>.dashed |>.named "ghost" ] ++
      starEdges ++
      moreStairs.zipIdx.map (fun (n, i) => scope (smallStair n) |>.named s!"stair{i}") ++
      lineNumbers.map (fun k => tooth (combAt (-1) k) axisY topY |>.named s!"line{k}") ++
      [ segment (.pt (stairMiddle, (turnedPlace deadEnd).2)) (.pt (stairMiddle, num axisY))
          |>.stroke (ink focusRole) |>.dashed |>.width (8 / 5) |>.named "plumb",
        stairArrow |>.named "arrow",
        scope [ tag (spot (-3 / 5) (13 / 50)) "third" .center (ink focusRole),
          tag (spot (-3 / 5) (2 / 25)) "direction" .center (ink focusRole) ]
          |>.named "arrowWord" ] ++
      starMarks ++
      moreStairs.zipIdx.map (fun (n, i) => midMark (midpointOf n) |>.named s!"mid{i}") ++
      [ midMark (midpointOf deadEnd) |>.named "middle",
        measure stairMiddle 0 axisY "$0.557$" |>.named "offset",
        measure (combAt (-1) 0) (combAt (-1) 1) (63 / 50) "$1.118$" |>.named "spacing",
        measure (combAt (-1) 0) (combAt 0 0) (63 / 50) "$0.618 \\times 1.118$" |>.named "slid" ] ++
      filmFloors.map (fun m => tag wordPlace (floorWord m) .east |>.named s!"floor{m}") ++
      lowerRows ++ [rowBase 3 |>.named "base3"]
    play :=
      [ beat "turn" "Turn the picture so that the third direction points right."
          [ create "arrow" |>.during showTime,
            together ((turnedNames ++ [s!"edge{shortLabels.idxOf deadEnd}", "arrow"]).map
              fun n => turnAbout n middle (-2 / 5)) |>.during 2,
            fadeIn "arrowWord" ],
        beat "middle" "The midpoint of this stair is 0.557 to the left of the window's center."
          [ allIn showTime [fadeOut "arrowWord", fadeIn "middle"],
            allIn showTime [create "centerLine", fadeIn "centerWord", fadeIn "axis"],
            create "plumb", fadeIn "offset" ],
        beat "comb" "Every stair up from floor −1 has its midpoint on one of these lines. They are \
            1.118 apart."
          [ allIn showTime (["offset", "plumb"].map fadeOut ++ [fadeIn "floor-1"] ++
              turnedNames.map fun n =>
                if n == s!"c{shortLabels.idxOf deadEnd}" || n == "c1" then wait 0 else fadeOut n),
            lagged (1 / 4) (moreStairs.zipIdx.map fun (_, i) =>
              together [fadeIn s!"stair{i}", fadeIn s!"mid{i}"]),
            wait (2 / 5),
            together [create "line0", create "line1"],
            together ((lineNumbers.filter fun k => k != 0 && k != 1).map (create s!"line{·}")),
            fadeIn "spacing" ],
        beat "slide" "One floor up, the lines have slid by 0.618 of the spacing."
          [ allIn showTime ((List.range moreStairs.length).flatMap (fun i =>
                [fadeOut s!"stair{i}", fadeOut s!"mid{i}"]) ++
              ["spacing", "arrow", "middle", "c1", s!"c{shortLabels.idxOf deadEnd}",
                s!"edge{shortLabels.idxOf deadEnd}"].map fadeOut ++ [fadeIn "ghost"]),
            upTo 0, fadeIn "slid" ],
        beat "floorOne" "On floor 1 they have slid by the same amount again."
          [allIn showTime [fadeOut "ghost", fadeOut "slid"], upTo 1],
        beat "floorTwo" "On floor 2, once more." [upTo 2],
        beat "floorThree" "And on floor 3." [upTo 3],
        beat "stack" "Each floor has its own comb of lines."
          [ allIn showTime [fadeOut "window", fadeOut "axis"],
            allIn moveTime ((lineNumbers.map fun k =>
                if (rowNumbers 3).contains k then
                  changeTo s!"line{k}" (tooth (combAt (-1) k) (rowY 3) (rowY 3 + toothHeight))
                else fadeOut s!"line{k}") ++
              [slide "floor3" (vsub (rowWord 3) wordPlace), fadeIn "base3"]),
            lagged (3 / 5) ([2, 1, 0, -1].map fun (m : Int) =>
              together [fadeIn s!"row{m}", fadeIn s!"base{m}", fadeIn s!"rowName{m}"]) ] ] }

end TDCSGFigures.Films.WallsFirst

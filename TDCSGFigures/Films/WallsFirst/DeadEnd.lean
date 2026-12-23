/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.WallsFirst.Star

/-!
# The film "A dead end"

The walk of the short example goes from the center `0` to `e₀` in the middle and on to `e₀ - e₂`,
just inside the rim of the window. The four other steps from there leave the window
(`deadEnd_distances`), so the walk has to come back.

The gap between the center `e₀ - e₂` and the rim is `0.0076`, less than a point of the page. A round
inset shows it. All places and moves are exact.

## Main definitions

* `aDeadEnd`: the film.
-/

namespace TDCSGFigures.Films.WallsFirst

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples
open TDCSGFigures.Films.Walls (startLabel middleLabel deadEnd failedPlaces rim)

/-- The whole picture: the window and the ends of the four failed steps. -/
def deadEndFrame : Scene.Frame :=
  { center := (9 / 20, -27 / 100), height := 59 / 20, aspect := 23 / 20 }

/-- The inset at the center `e₀ - e₂`. -/
def rimMagnifier : Magnifier :=
  { source := starPlace deadEnd, factor := 16, center := spot (43 / 25) (3 / 10), radius := 1 / 2 }

/-- The inset with the rim, the step to the center, and the walker on it. -/
def rimInset : Elem Num :=
  magnified rimMagnifier
    [ boldStep (starPlace middleLabel) (starPlace deadEnd),
      windowCircle middle rim, point (starPlace deadEnd) ]
    [ tag (spot (193 / 100) (1 / 5)) "rim" .center (ink windowRole),
      tag (spot (43 / 25) (43 / 50)) "enlarged $16\\times$" .south (ink quietRole) ]

/-- The four steps that leave the window, as the objects `fail-i`, with open ends `ring-i`. -/
def failedSteps : List (Elem Num) :=
  failedPlaces.zipIdx.flatMap fun (n, i) =>
    [ stepLine (starPlace deadEnd) (starPlace n) false |>.width (6 / 5) |>.named s!"fail{i}",
      openEnd (starPlace n) |>.named s!"ring{i}" ]

/-- The walker goes from one center to another, and the lines `ways` are drawn behind it. -/
def walkTo (n m : Label) (ways : List String := []) : Clip Num :=
  allIn moveTime (slide "walker" (vsub (starPlace m) (starPlace n)) :: ways.map create)

/-- **A dead end.** -/
def aDeadEnd : Scene Num := withPoster (name := "spokes")
  { title := "A dead end"
    description := "A circular window with six centers, one in the middle joined to five around \
      it. A walker goes from the center on the left to the middle and on to a center just inside \
      the rim. Four dashed steps from there end outside the window, and the walker goes back to the \
      middle."
    width := filmWidth
    frame := deadEndFrame
    stage :=
      [ windowCircle middle rim |>.named "window",
        tag (spot (-1 / 2) (-23 / 50)) "window" .center (ink windowRole) |>.named "windowWord" ] ++
      starEdges ++
      [ boldStep (starPlace startLabel) (starPlace middleLabel) |>.named "way1",
        boldStep (starPlace middleLabel) (starPlace deadEnd) |>.named "way2" ] ++
      failedSteps ++ starMarks ++
      [ rimInset |>.named "glass", point (starPlace startLabel) |>.named "walker" ]
    play :=
      [ lookAt (0, 0) (23 / 10) 0,
        beat "centers" "The walk of the last chapter, in its window."
          [ lagged (1 / 4) ([1, 0, 2, 3, 4, 5].map fun i => fadeIn s!"c{i}"),
            lagged (1 / 5) (outerLabels.map fun (_, i) => create s!"edge{i}" |>.during showTime),
            fadeIn "walker" ],
        beat "middle" "One step to the center in the middle." 
          [walkTo startLabel middleLabel ["way1"]],
        beat "rim" "Another step, to a center just inside the rim."
          [ walkTo middleLabel deadEnd ["way2"], wait (3 / 10),
            together [lookAt (1, -1 / 10) (23 / 10), fadeOut "windowWord"],
            fadeIn "glass" |>.during showTime ],
        beat "spokes" "Every other step from here leaves the window."
          [ together [fadeOut "glass" |>.during showTime, lookBack deadEndFrame,
              fadeIn "windowWord"],
            lagged (3 / 5) ((List.range 4).map fun i =>
              seq [ create s!"fail{i}" |>.during (4 / 5), fadeIn s!"ring{i}" |>.during (2 / 5),
                pulse s!"ring{i}" (8 / 5) |>.during (7 / 10) ]) ],
        beat "back" "The only way on is back. Why here?"
          [ together ((List.range 4).flatMap fun i =>
              [fade s!"fail{i}" (3 / 5), fade s!"ring{i}" (3 / 5)]),
            walkTo deadEnd middleLabel ] ] }

end TDCSGFigures.Films.WallsFirst

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film

/-!
# Samples of what a film can do

One small scene for each tool of the common style that the views, the trails, the changes of shape and
the numbers are made with. They are not films of the blueprint: `tdcsg-film-preview` writes one when
its name is given, and `TDCSGTests.Films.Samples` checks them.

## Main definitions

* `viewSample`: the view goes to a point, follows it under turns by a fifth, and goes back.
* `insetSample`: an inset comes in, follows a point, goes nearer and leaves.
* `morphSample`: a segment goes to an arc, and a formula to another.
* `numberSample`: a radius and a count that run, fixed to the page.
* `eightSample`: turns by an eighth, over `ℚ(√2)`, and a trail that fades.
* `samples`: the list.
-/

namespace TDCSGFigures.Films.Samples

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene

/-- The radius of the disks. -/
def reach : Num := num (213 / 100)

/-- The two circles, with their centers. -/
def disks : List (Elem Num) :=
  [ disk (.pt (spot (-1) 0)) reach |>.stroke (ink leftRole) |>.named "left",
    disk (.pt (spot 1 0)) reach |>.stroke (ink rightRole) |>.named "right",
    leftCenter (spot (-1) 0), rightCenter (spot 1 0) ]

/-- The frame of the samples. -/
def samplesFrame : Frame := { height := 5, aspect := 13 / 10 }

/-- Two turns about the right center, clockwise, and one about the left center. -/
def threeTurns : List (Pt × Turn) := [(spot 1 0, -1 / 5), (spot 1 0, -1 / 5), (spot (-1) 0, -1 / 5)]

/-- The view goes to a point, follows it, and goes back. The trail stays. -/
def viewSample : Scene Num := withPoster (name := "back")
  { title := "The view follows a point"
    description := "A point turns twice about the right center and once about the left center of two \
      overlapping disks, and the view goes with it."
    width := filmWidth
    frame := samplesFrame
    stage := disks ++ [point (spot (43 / 50) 0) |>.named "walker"]
    trails := [keepTrail "walker"]
    play :=
      [ beat "near" "The view goes to the point." [lookAt (43 / 50, 0) 3],
        beat "turns" "The view keeps the point in its center."
          [keepCentered "walker" (turnsAbout "walker" threeTurns)],
        beat "back" "The view goes back, and the trail shows the way." [lookBack samplesFrame] ] }

/-- An inset comes in, follows a point, goes nearer and leaves. -/
def insetSample : Scene Num := withPoster (name := "follow")
  { title := "An inset follows a point"
    description := "A round mark turns about the right center of two overlapping disks. A box in the \
      corner shows its neighborhood enlarged."
    width := filmWidth
    frame := samplesFrame
    stage := disks ++ [point (spot (43 / 50) 0) |>.named "walker"]
    trails := [keepTrail "walker"]
    insets := [closeUp samplesFrame "glass" (43 / 50, 0) (4 / 5) (1 / 50, 1 / 50) (8 / 25, 8 / 25)]
    play :=
      [ beat "enter" "A small part of the picture, enlarged." [fadeIn "glass"],
        beat "follow" "The inset follows the point."
          [followIn "glass" "walker" (turnsAbout "walker" threeTurns)],
        beat "nearer" "The inset goes nearer, and leaves."
          [ (zoom 4).inView "glass" |>.during moveTime, fadeOut "glass" ] ] }

/-- The chord as a segment. -/
def straight : Elem Num :=
  segment (.pt (spot (-2) 0)) (.pt (spot 2 0)) |>.stroke (ink (pieceRole 1)) |>.width 3

/-- The chord as a circle, from its lowest point. -/
def bent : Elem Num :=
  draw (Path.start (.pt (spot 0 (-1))) |>.arcTo (.pt middle) (.pt (spot 0 1))
    |>.arcTo (.pt middle) (.pt (spot 0 (-1)))) |>.stroke (ink (pieceRole 1)) |>.width 3

/-- A segment goes to a circle, and a formula to another. -/
def morphSample : Scene Num := withPoster (name := "bend")
  { title := "A chord becomes a circle"
    description := "A straight line bends until its ends meet and it is a circle. Below, a formula \
      changes into another."
    width := filmWidth
    frame := samplesFrame
    stage :=
      [ straight |>.named "chord",
        formula "eq" "r^2 = 3 + \\varphi" |>.pos (.pt (spot 0 (-9 / 5))) |>.innerSep 0 ]
    play :=
      [ beat "bend" "Join the ends of the chord." [changeTo "chord" bent],
        beat "formula" "The formula is solved for the radius."
          [rewrite "eq" "r = \\sqrt{3 + \\varphi}"] ] }

/-- A radius with two decimals and a whole number, which keep their place while the view moves. -/
def numberSample : Scene Num := withPoster (name := "grow")
  { title := "Numbers that run"
    description := "Two disks grow from the radius 1.5 to the radius 2.1. A number shows the radius, \
      and a second one counts to 40."
    width := filmWidth
    frame := samplesFrame
    trackers := [("r", 3 / 2), ("n", 0)]
    derived :=
      [ tracking fun v => disk (.pt (spot (-1) 0)) (num (v "r")) |>.stroke (ink leftRole),
        tracking fun v => disk (.pt (spot 1 0)) (num (v "r")) |>.stroke (ink rightRole),
        decimal "radius" "r" (spot (-3) (11 / 5)) 2 "$r = " "$",
        counter "places" "n" (spot (9 / 5) (11 / 5)) "places: " ]
    pinned := ["radius", "places"]
    play :=
      [ beat "grow" "The disks grow, and the number shows the radius." [set "r" (21 / 10)],
        beat "count" "A number counts at a steady rate while the view goes nearer."
          [together [count "n" 40 2, lookAt (0, 0) 4 2]] ] }

/-- The corner number `k` of the regular octagon about the right center. -/
def corner8 (k : Nat) : QSqrt 2 × QSqrt 2 := vadd (at_ 1 0) (vertex 8 k)

/-- A point turns by eighths, exactly, over `ℚ(√2)`. Its trail fades. -/
def eightSample : Scene (QSqrt 2) := withPoster (name := "eighths")
  { title := "Turns by an eighth"
    description := "A point makes three turns by an eighth of a full turn about the center of a \
      circle, from corner to corner of an octagon."
    width := filmWidth
    frame := { center := (1, 0), height := 3, aspect := 13 / 10 }
    stage :=
      [ disk (.pt (at_ 1 0)) 1 |>.stroke (ink rightRole), rightCenter (at_ 1 0) ] ++
      (List.range 8).map (fun k => openEnd (corner8 k)) ++ [point (corner8 0) |>.named "walker"]
    trails := [fadeTrail "walker"]
    play :=
      [ beat "eighths" "Three turns by an eighth."
          [turnsAbout "walker" (List.replicate 3 (at_ 1 0, 1 / 8))] ] }

/-- The samples. -/
def samples : List Film := [
  { name := "sample-view", scene := viewSample, caption := "A view that follows, and a trail." },
  { name := "sample-inset", scene := insetSample, caption := "An inset that follows." },
  { name := "sample-morph", scene := morphSample, caption := "Changes of shape." },
  { name := "sample-numbers", scene := numberSample, caption := "Numbers that run." },
  { Field := QSqrt 2, name := "sample-eight", scene := eightSample
    caption := "Order eight, and a trail that fades." } ]

end TDCSGFigures.Films.Samples

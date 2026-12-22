/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Walls
import TDCSGFigures.Films.Style

/-!
# The film "The walk meets a wall"

Above, the window of the short walk (`r = 2.13`, window centre `0.93`), turned so that the arrow of
the watched counter `n₂` points right, with the strip in which the midpoint of an ordinary stair
lies, and the comb of one floor. Below, the floors of the counter as shelves. A center has the same
horizontal place in both, so the stair of the walk leans in the same way in both, and its midpoint is
under the line of the comb that it belongs to. The heights of the shelves are a choice of the
drawing.

The origin is the center of the window. All places, lines and moves are exact, also between two
floors, where the comb slides by `(φ - 1) L` for each floor (`comb_slides`).

## Main definitions

* `walkMeetsWall`: the film.
-/

namespace TDCSGFigures.Films.Walls

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples

/-! ### The window with the strip and the comb -/

/-- The radius of the window, `r/2`. -/
def rim : Num := num (radius / 2)

/-- Half the width of the strip, `L/2 - η`. -/
def stripHalf : Num := ofSqrt5 (stripEdge radiusSq)

/-- The line number `k` of the comb at the floor `u`, which goes through all values between two floors
while the comb slides: `(φ - 1) L` further to the right for each floor. -/
def combAt (u : Rat) (k : Int) : Num :=
  let start := (combLine shortX 2 (-1) k).getD (rat 0)
  ofSqrt5 (start + (phi - rat 1) * period * rat (u + 1))

/-- The vertical line at `x` from the height `-h` to the height `h`. -/
def upright (x : Num) (h : Rat) : Elem Num := segment (.pt (x, num (-h))) (.pt (x, num h))

/-- The strip to the part `s` of its width. -/
def stripBand (s : Rat) (h : Rat) : Elem Num :=
  let x := num s * stripHalf
  region (polygon [.pt (-x, num (-h)), .pt (x, num (-h)), .pt (x, num h), .pt (-x, num h)])
    (ink focusRole) (1 / 6)

/-- The line of a comb at `x`: in the color of the focus when it is in the strip; else faint, or in
the color of a wall, to the part `wall`. -/
def combStroke (x : Num) (wall h : Rat) : Elem Num :=
  let within := klt x stripHalf && klt (-x) stripHalf
  if within then upright x h |>.stroke (ink focusRole) |>.width (13 / 5)
  else upright x h |>.stroke (.mix .faint (ink goodRole) wall) |>.width (8 / 5 + wall * 3 / 5)

/-- The lines of the comb at the floor `u`. -/
def comb (u wall h : Rat) : List (Elem Num) :=
  (intsFrom (-3) 7).map fun k => combStroke (combAt u k) wall h

/-! ### The walk -/

/-- The place of a center in the turned window. -/
def turnedPlace (n : Label) : Pt := place (turnedCentre n)

/-- The first center of the walk. -/
def startLabel : Label := #[0, 0, 0, 0, 0]

/-- The center `e₀` in the middle. -/
def middleLabel : Label := #[1, 0, 0, 0, 0]

/-- The height of a shelf in the picture. -/
def shelfHeight (m : Rat) : Rat := -217 / 100 + m * 33 / 100

/-- The place of a center on its shelf: its horizontal place in the turned window, on the floor that
its counter `n₂` gives. -/
def onShelf (n : Label) : Pt := ((turnedPlace n).1, num (shelfHeight (n.getD 2 0)))

/-- The walker goes from one center to another, in both panels, and its trails are drawn. -/
def walk (n m : Label) (trails : List String := []) (d : Rat := moveTime) : Clip Num :=
  allIn d ([ slide "walker" (vsub (turnedPlace m) (turnedPlace n)),
    slide "climber" (vsub (onShelf m) (onShelf n)) ] ++ trails.map create)

/-- The walker goes from one center to another, on the shelves alone. -/
def climb (n m : Label) (trails : List String := []) : Clip Num :=
  allIn 1 (slide "climber" (vsub (onShelf m) (onShelf n)) :: trails.map create)

/-- A line of the trail of the walker. -/
def trail (a b : Pt) : Elem Num :=
  segment (.pt a) (.pt b) |>.stroke (ink focusRole) |>.width 3

/-- A center with the mark of its kind. -/
def centerMark (n : Label) (p : Pt) : Elem Num :=
  if weight n == 0 then leftCenter p else rightCenter p

/-! ### The film -/

/-- The number of a floor, with a true minus sign. -/
def floorWord (m : Int) : String :=
  if m < 0 then "floor $-" ++ toString m.natAbs ++ "$" else s!"floor ${m}$"

/-- The inset at the left edge of the strip. -/
def edgeMagnifier : Magnifier :=
  { source := spot (-5588 / 10000) 0, factor := 40, center := spot (-171 / 100) 0, radius := 3 / 5 }

/-- The side of the greatest place of a stair in the window, `r/2 - 1/2`. -/
def stairLimit : Num := num (radius / 2 - 1 / 2)

/-- The shelves of the floors `2` to `-2`, each with its name, and a thick line `now…` for the shelf
of the floor whose lines are in the window. -/
def shelves : List (Elem Num) :=
  (intsFrom (-2) 5).flatMap fun (m : Int) =>
    let y := num (shelfHeight m)
    [ segment (.pt (-rim, y)) (.pt (rim, y)) |>.faint |>.width (6 / 5) |>.named s!"shelf{m}",
      tag (-rim - num (1 / 5), y) (floorWord m) .east |>.named s!"name{m}" ] ++
    if m < -1 then [] else
      [ segment (.pt (-rim, y)) (.pt (rim, y)) |>.stroke (if m < 0 then .ink else ink focusRole)
          |>.width 3 |>.named s!"now{m}" ]

/-- The horizontal place of the midpoint of the stair that the walk takes to the dead end. -/
def stairMiddle : Num :=
  num (1 / 2) * ((turnedPlace middleLabel).1 + (turnedPlace deadEnd).1)

/-- The upper panel: the window, the walk with the stair and its midpoint, and the failed steps. -/
def upperStage : List (Elem Num) :=
  let a := turnedPlace startLabel
  let b := turnedPlace middleLabel
  let c := turnedPlace deadEnd
  [ stepLine a b |>.named "step1", trail b c |>.named "step2",
    tag (spot (-17 / 50) (1 / 12)) "stair" .center (ink focusRole) |>.named "stairWord",
    marker (stairMiddle, b.2) .circle 7 (ink focusRole) |>.named "middle" ] ++
  failedPlaces.zipIdx.flatMap (fun (n, i) =>
    [ stepLine c (turnedPlace n) false |>.named s!"fail{i}",
      openEnd (turnedPlace n) |>.named s!"ring{i}" ]) ++
  [ leftCenter a |>.named "c0", rightCenter b |>.named "c1", leftCenter c |>.named "c2",
    point a |>.named "walker" ]

/-- The lower panel: the floors and the walk on them. -/
def lowerStage : List (Elem Num) :=
  shelves ++
  [ segment (.pt (-rim, num (shelfHeight (-1)))) (.pt (rim, num (shelfHeight (-1))))
      |>.stroke (ink goodRole) |>.width 4 |>.named "wall",
    tag (rim + num (1 / 10), num (shelfHeight (-1))) "a wall" .west (ink goodRole)
      |>.named "wallWord",
    trail (onShelf startLabel) (onShelf middleLabel) |>.named "trail1",
    trail (onShelf middleLabel) (onShelf deadEnd) |>.named "trail2",
    trail (onShelf middleLabel) (onShelf #[1, 0, 0, -1, 0]) |>.named "trail3",
    point (onShelf startLabel) |>.named "climber" ]

/-- What follows the tracked values: the width `strip` of the strip, the floor `u` of the comb, the
color `wall` of its lines, and the opacities `upper` of the upper panel, `comb` and `inset`. -/
def wallDerived : List ((String → Rat) → Elem Num) :=
  [ fun v => showing (v "upper")
      [stripBand (v "strip") (6 / 5)] |>.clip (.disk (.pt middle) rim) |>.onLayer .background,
    fun v => showing (v "comb") (comb (v "u") (v "wall") (6 / 5))
      |>.clip (.disk (.pt middle) rim) |>.onLayer .background,
    fun v => showing (v "comb")
      [ tag (rim + num (1 / 10), num (9 / 10)) "lines of" .west,
        tag (rim + num (1 / 10), num (37 / 50)) (floorWord (v "u" + 1 / 2).floor) .west ],
    fun v => showing (v "inset") [magnified edgeMagnifier
      [ stripBand 1 1,
        upright (-stairLimit) 1 |>.stroke (ink windowRole),
        combStroke (combAt (-1) 0) (v "wall") 1 ]
      [ tag (spot (-66 / 50) 0) "strip",
        segment (.pt (edgeMagnifier.shown (-stairLimit), num (11 / 20)))
          (.pt (edgeMagnifier.shown (-stairLimit), num (17 / 25)))
          |>.stroke (ink windowRole) |>.width fineLine,
        tag (spot (-91 / 50) (39 / 50)) "last stair that fits" .center (ink windowRole),
        edgeMagnifier.words ]] ]

/-- The names of the parts of the upper panel that the last step dims. -/
def upperNames : List String :=
  ["window", "step1", "step2", "stairWord", "middle", "c0", "c1", "c2", "walker"]

/-- **The walk meets a wall.** -/
def walkMeetsWall : Scene Num := withPoster (name := "deadEnd")
  { title := "The walk meets a wall"
    description := "Above, a circular window with a vertical strip in its middle and evenly spaced \
      vertical lines. Below, five shelves, the floors of one counter. On the floors 2, 1 and 0 a line \
      falls in the strip. On floor -1 the lines miss it, and the shelf is a wall. A walker goes down \
      to floor -1, finds no other way on, and comes back up."
    width := filmWidth
    frame := { center := (-1 / 4, -23 / 25), height := 107 / 25, aspect := 215 / 214 }
    trackers := [("strip", 0), ("u", 2), ("upper", 1), ("comb", 0), ("wall", 0), ("inset", 0)]
    stage := [windowCircle middle rim |>.named "window"] ++ upperStage ++ lowerStage
    derived := wallDerived.map tracking
    play :=
      [ beat "strip" "The strip where ordinary stairs stand."
          [ set "strip" 1 |>.during moveTime ],
        beat "inside" "The lines are where the midpoint of a stair can be. On these floors \
            one falls in the strip."
          [ together [set "comb" 1, fadeIn "now2"] |>.during showTime, wait 2,
            together [set "u" 1, fadeOut "now2", fadeIn "now1"] |>.during moveTime, wait 1,
            together [set "u" 0, fadeOut "now1", fadeIn "now0"] |>.during moveTime ],
        beat "missed" "On floor −1 the lines miss it on both sides."
          [ together [set "u" (-1), fadeOut "now0", fadeIn "now-1"] |>.during moveTime ],
        beat "close" "The line is outside the strip by less than 0.003. A stair still fits, but only \
            as a dead end."
          [allIn showTime [set "inset" 1]],
        beat "wall" "Floor −1 is a wall."
          [ together [create "wall", set "wall" 1, fadeIn "wallWord"] |>.during 1 ],
        beat "stair" "The walk may take the stair."
          [ allIn showTime [set "inset" 0],
            together (["c0", "walker", "climber"].map fadeIn),
            walk startLabel middleLabel ["step1", "trail1"], fadeIn "c1",
            walk middleLabel deadEnd ["step2", "trail2"],
            together (["c2", "stairWord", "middle"].map fadeIn) ],
        beat "deadEnd" "It arrives at a dead end."
          [ lagged (1 / 3) ((List.range 4).map fun i =>
              seq [create s!"fail{i}" |>.during (4 / 5), fadeIn s!"ring{i}"]) ],
        beat "back" "It has to come back by the same stair. It never gets to floor −2."
          [ together ((List.range 4).flatMap fun i => [fadeOut s!"fail{i}", fadeOut s!"ring{i}"]),
            walk deadEnd middleLabel ],
        beat "rest" "If the first step does not already cross it, a walk can touch a wall but never \
            pass it."
          [ allIn showTime (upperNames.map (fade · (1 / 4)) ++
              [set "comb" (1 / 4), set "upper" (1 / 4)]),
            climb middleLabel #[1, 0, 0, -1, 0] ["trail3"],
            climb #[1, 0, 0, -1, 0] middleLabel, climb middleLabel startLabel ] ] }

end TDCSGFigures.Films.Walls

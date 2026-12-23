/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.OtherWalls.Data
import TDCSGFigures.Films.Style

/-!
# The film "One wall per direction"

For turns by an eighth, below the critical radius, floor `0` of a walk is a wall in the sense of the
chapter on fifths, and yet the walk gets to floor `1`, in a small cap at the top of the window. Every
visit to the cap ends on the floor where it began, so the visit is not counted, and the wall holds. The
same in a second direction leaves finitely many places. At the critical radius a visit can climb two
floors, and the argument stops.

Above is the window at `r = 1.71`, with the origin at its center, and below are the floors as shelves,
as in the film "The walk meets a wall". The walker has the same horizontal place in both. All places,
lines, steps and turns are exact, over `ℚ(√2)` (`TDCSGFigures.Films.OtherWalls.Data`), and so is the
window. *Illustration*: the caps are drawn from the height `4/5` instead of `0.853`, except in the last
three steps, where they have the width that they have at the critical radius, `0.002` wider on each side
than at `1.71`; the ends of arcs and of the lines of the heights are rounded; the heights of the shelves are a choice of the
drawing; and the last radius is `2 lastRim`, less than `10⁻⁸` below the critical one.

## Main definitions

* `glass`: a round inset over any field, with a rational source.
* `oneWall`: the film.
-/

namespace TDCSGFigures.Films.OneWall

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Films.OtherWalls

/-- A point of the plane of the film. -/
abbrev Spot := Q2 × Q2

/-! ### Places -/

/-- A rational number within `10⁻⁹` of a number of `ℚ(√2)` with small coefficients. -/
def nearQ (x : Q2) : Rat := x.a + x.b * 14142135623731 / 10 ^ 13

/-- The center of the window. -/
def center : Spot := at_ 0 0

/-- The height of the shelf of the floor `m` in the picture. -/
def shelfY (m : Rat) : Rat := -13 / 10 - (1 - m) * 3 / 20

/-- The place under `p` on the shelf of the floor `m`. -/
def below (p : Spot) (m : Int) : Spot := (p.1, rat2 (shelfY m))

/-- The place of a vertex on the shelf of its floor. -/
def onFloor (v : Vertex) : Spot := below (positionAt v) (floorAt v)

/-- The place of a vertex on the shelf of its counted floor. -/
def onCounted (v : Vertex) : Spot := below (positionAt v) (countedFloor v)

/-- The place of a vertex after the picture is turned by an eighth. -/
def turnedPosition (v : Vertex) : Spot := (slant * (v.side - heightAt v), turnedAt v)

/-! ### Lines -/

/-- A stair: a bold line in the color of the focus. -/
def stairLine (a b : Spot) : Elem Q2 :=
  segment (.pt a) (.pt b) |>.stroke (ink focusRole) |>.width 3

/-- A step between two vertices, a stair or not. -/
def walked (v w : Vertex) : Elem Q2 :=
  if v.h == w.h then stepLine (positionAt v) (positionAt w)
  else stairLine (positionAt v) (positionAt w)

/-- The midpoint of a stair. -/
def middleMark (p : Spot) (d : Rat := 7) : Elem Q2 := marker p .circle d (ink focusRole)

/-- Half the length of the horizontal chord of the window at the height `y`, rounded. -/
def halfChord (y : Q2) : Rat := sqrtNear (rimAt * rimAt - nearQ y * nearQ y)

/-- The chord of the window at the height `y`. -/
def chordAt (y : Q2) : Elem Q2 :=
  segment (.pt (rat2 (-halfChord y), y)) (.pt (rat2 (halfChord y), y))

/-- The horizontal line at the height `y` with the ends `±s`. -/
def levelLine (y : Q2) (s : Rat) : Elem Q2 := segment (.pt (rat2 (-s), y)) (.pt (rat2 s, y))

/-- The strip to the part `t` of its height, with the ends `±s`. -/
def bandTo (t s : Rat) : Elem Q2 :=
  let y := rat2 t * stripAt
  region (polygon [.pt (rat2 (-s), -y), .pt (rat2 s, -y), .pt (rat2 s, y), .pt (rat2 (-s), y)])
    (ink focusRole) (1 / 6)

/-- A line for midpoints at the height `y`: in the color of the focus in the strip, else faint, or
green to the part `wall`. -/
def combLineAt (y : Q2) (wall s : Rat) : Elem Q2 :=
  if isInStrip y then levelLine y s |>.stroke (ink focusRole) |>.width (13 / 5)
  else levelLine y s |>.stroke (.mix .faint (ink goodRole) wall) |>.width (8 / 5 + wall * 3 / 5)

/-! ### The caps -/

/-- The role of the caps: the third color of the pieces. -/
def capRole : String := pieceRole 3

/-- The cap at the top of the window moved by `down`, drawn from the height `drawnThreshold`. -/
def capAt (down : Rat) : Elem Q2 :=
  let y := drawnThreshold - down
  let x := sqrtNear (rimAt * rimAt - drawnThreshold * drawnThreshold)
  draw (Path.start (.pt (at_ x y)) |>.arcTo (.pt (at_ 0 (-down))) (.pt (at_ (-x) y)) |>.close)
    |>.paint (.flat (ink capRole) true) |>.fillOpacity (2 / 5) |>.stroke (ink capRole)
    |>.width (6 / 5)

/-- The cap at the critical radius in its true width, moved by `down`, with the corner
`cornerEight`. Its outline is thicker than the cap is deep. -/
def trueCapAt (down : Rat) : Elem Q2 :=
  let (y, x) := cornerEight
  draw (Path.start (.pt (x, y - rat2 down)) |>.arcTo (.pt (at_ 0 (-down)))
      (.pt (-x, y - rat2 down)) |>.close)
    |>.paint (.flat (ink capRole) true) |>.stroke (ink capRole) |>.width 3

/-! ### The inset -/

/-- The magnification of the insets. -/
def insetFactor : Rat := 200

/-- The center and the radius of the insets. -/
def insetCenter : Rat × Rat := (-27 / 20, 41 / 100)

@[inherit_doc insetCenter]
def insetRadius : Rat := 19 / 50

/-- The elements `body` around the rational point `c`, enlarged `insetFactor` times in a round inset,
with the elements `notes` over it. A thin line leads from the inset to its source. -/
def glass (c : Rat × Rat) (body notes : List (Elem Q2)) : Elem Q2 :=
  let o := at_ insetCenter.1 insetCenter.2
  let rim := disk (.pt o) (rat2 insetRadius)
  let dx := c.1 - insetCenter.1
  let dy := c.2 - insetCenter.2
  let k := insetRadius / sqrtNear (dx * dx + dy * dy)
  scope ([ segment (.pt (at_ (insetCenter.1 + k * dx) (insetCenter.2 + k * dy))) (.pt (at_ c.1 c.2))
        |>.faint |>.width fineLine,
      rim |>.paint (.flat .page true) |>.noStroke,
      scope body |>.shift (at_ (-c.1) (-c.2)) |>.scale (rat2 insetFactor) |>.shift o
        |>.clip (.disk (.pt o) (rat2 insetRadius)),
      rim |>.stroke .faint,
      tag (at_ insetCenter.1 (insetCenter.2 - insetRadius - 1 / 20)) "enlarged $200\\times$" .north
        (ink quietRole) ] ++ notes)

/-- The part shown by the first inset: the upper edge of the strip, where the stair to the cap has its
midpoint. -/
def edgeSource : Rat × Rat := (-35355 / 100000, 1 / 2)

/-- The part shown by the second inset: the end of the step that must stay impossible. -/
def endSource : Rat × Rat := (nearQ forbiddenEnd.1, nearQ forbiddenEnd.2)

/-! ### The stage -/

/-- The names `a` and `t` with a number: the steps of the approach, above and on the shelves. -/
def approachSteps : List (Vertex × Vertex) := approach.zip approach.tail

/-- The number of a floor, with a true minus sign. -/
def floorName (m : Int) : String :=
  if m < 0 then "floor $-" ++ toString m.natAbs ++ "$" else s!"floor ${m}$"

/-- The eight steps from one point, with the heights that they climb. -/
def starStage : List (Elem Q2) :=
  let level := fun (y : Q2) (w : String) (i : Nat) =>
    [ segment (.pt (rat2 (-1), y)) (.pt (rat2 (26 / 25), y)) |>.faint.dashed |>.named s!"level{i}",
      tag (rat2 (27 / 25), y) w .west |>.named s!"height{i}" ]
  level (rat2 1) "$1$" 0 ++ level slant "$0.707$" 1 ++ level (rat2 0) "$0$" 2 ++
    level (-slant) "$-0.707$" 3 ++ level (rat2 (-1)) "$-1$" 4 ++
  (List.range 8).map (fun j =>
    let e := arrow (.pt center) (.pt (vertex 8 j))
    (if j % 2 == 1 then e.stroke (ink focusRole) |>.width 3 else e.width (8 / 5))
      |>.named s!"star{j}") ++
  [point center |>.named "hub"]

/-- The shelf of the floor `m` with its name. -/
def shelf (m : Int) : List (Elem Q2) :=
  let y := rat2 (shelfY m)
  [ levelLine y rimAt |>.faint |>.width (6 / 5) |>.named s!"shelf{m}",
    tag (rat2 (-rimAt - 9 / 100), y) (floorName m) .east |>.named s!"name{m}" ]

/-- The floors `1` to `-7`. -/
def floors : List Int := intsFrom (-7) 9

/-- What is known at the right of a shelf. -/
def shelfWord (m : Int) (w : String) (i : Ink) (n : String) : Elem Q2 :=
  tag (rat2 (rimAt + 9 / 100), rat2 (shelfY m)) w .west i |>.named n

/-- The place of a vertex just above the shelf of its floor, clear of the thick line of the wall. -/
def overWall (v : Vertex) : Spot := vadd (onFloor v) (at_ 0 (1 / 30))

/-- The shelves, the approach and the visit on them, and the climber. -/
def lowerStage : List (Elem Q2) :=
  floors.flatMap shelf ++ shelf 2 ++
  [ levelLine (rat2 (shelfY 0)) rimAt |>.stroke (ink goodRole) |>.width 5 |>.named "wall",
    shelfWord 0 "a wall" (ink goodRole) "wallWord",
    shelfWord 1 "not counted" (ink quietRole) "ghostWord" ] ++
  approachSteps.zipIdx.map (fun ((v, w), i) => stairLine (onFloor v) (onFloor w) |>.named s!"t{i}") ++
  [ stairLine (onFloor leftFoot) (onFloor capPoint) |>.named "over1",
    stairLine (onFloor capPoint) (onFloor rightFoot) |>.named "over2",
    polyline [.pt (onFloor leftFoot), .pt (onFloor capPoint), .pt (onFloor rightFoot)]
      |>.stroke (ink focusRole) |>.dashed |>.width (12 / 5) |>.named "ghost",
    stairLine (overWall leftFoot) (overWall rightFoot) |>.named "flat" ]

/-- The cap and its copy with their names. -/
def capStage : List (Elem Q2) :=
  [ capAt 0 |>.named "cap", capAt 1 |>.named "copy",
    tag (at_ (8 / 25) (91 / 100)) "cap" .west (ink capRole) |>.named "capWord",
    tag (at_ (8 / 25) (-3 / 50)) "copy" .west (ink capRole) |>.named "copyWord",
    trueCapAt 0 |>.named "trueCap", trueCapAt 1 |>.named "trueCopy",
    tag (at_ (1 / 5) (91 / 100)) "cap" .west (ink capRole) |>.named "trueCapWord",
    tag (at_ (1 / 5) (-3 / 20)) "copy" .west (ink capRole) |>.named "trueCopyWord" ]

/-- The upper panel: the approach, the visit, and the walker. -/
def upperStage : List (Elem Q2) :=
  approachSteps.zipIdx.map (fun ((v, w), i) => walked v w |>.named s!"a{i}") ++
  [ walked leftFoot capPoint |>.named "up", walked capPoint rightFoot |>.named "down",
    walked capPoint copyPoint |>.named "drop" ] ++
  copyFails.zipIdx.flatMap (fun (v, i) =>
    [ stepLine (positionAt copyPoint) (positionAt v) false |>.named s!"fail{i}",
      openEnd (positionAt v) |>.named s!"ring{i}" ]) ++
  [ middleMark (middleOf (approach.getD 1 start) (approach.getD 2 start)) |>.named "middle2",
    middleMark (middleOf (approach.getD 3 start) (approach.getD 4 start)) |>.named "middle1",
    middleMark (middleOf leftFoot capPoint) |>.named "middle",
    point (turnedPosition leftFoot) |>.named "one",
    point (positionAt (approach.headD capPoint)) |>.named "walker" ]

/-- The names of the parts of the whole walk that enter with the layer `i`. -/
def webName (i : Nat) : String := s!"web{i}"

/-- The walk, layer by layer of the search from the cap: the places of the layer `i`, and the same on
the shelves of their counted floors (`den…`). -/
def webStage : List (Elem Q2) :=
  let small := fun (p : Spot) => marker p .circle 6 .ink
  layers.zipIdx.flatMap fun (layer, i) =>
    [ scope (layer.map fun v => small (positionAt v)) |>.named (webName i),
      scope (layer.map fun v => small (onCounted v)) |>.named s!"den{i}" ]

/-- The stairs that touch no cap, as thin lines, and their midpoints. -/
def stairStage : List (Elem Q2) :=
  [ scope (plainStairs.map fun (v, w) => segment (.pt (positionAt v)) (.pt (positionAt w))
      |>.stroke (ink focusRole) |>.width 1 |>.opacity (3 / 5)) |>.named "stairs",
    scope (plainStairs.map fun (v, w) =>
    node "" "" |>.pos (.pt (middleOf v w)) |>.shape .rect |>.innerSep 0 |>.minSize 5 5
        |>.paint (.flat (ink focusRole) true) |>.stroke .page |>.width (1 / 2)) |>.named "middles" ]

/-- The lines of the heights in the two directions, and the two through one place. -/
def heightStage : List (Elem Q2) :=
  let thin := fun (y : Q2) => chordAt y |>.stroke (ink windowRole) |>.width fineLine
  let own := fun (y : Q2) => chordAt y |>.stroke (ink focusRole) |>.width (11 / 5)
  [ scope (heights.map thin) |>.named "rows", scope (turnedHeights.map thin) |>.named "newRows",
    own (heightAt leftFoot) |>.rotate (1 / 8) center |>.named "ownRow",
    own (turnedAt leftFoot) |>.named "ownNewRow" ]

/-- The floors of the visit at the critical radius: a stair, an upright step, a stair. -/
def criticalFloors : List Int := [0, 1, 1, 2]

/-- The visit at the critical radius, above and on the shelves. -/
def criticalPlaces : List (Spot × Spot) :=
  (criticalVisit.zip criticalFloors).map fun (p, m) => (p, below p m)

/-- The place number `i` of the visit at the critical radius: above, and on the shelves. -/
def criticalPlace (i : Nat) : Spot × Spot := criticalPlaces.getD i (center, center)

/-- The last scene: the step that must stay impossible, and the visit that uses it. -/
def criticalStage : List (Elem Q2) :=
  let p := fun i => (criticalPlace i).1
  let q := fun i => (criticalPlace i).2
  [ stairLine (p 0) (p 1) |>.named "c0", stepLine (p 1) (p 2) |>.named "c1",
    stairLine (p 2) (p 3) |>.named "c2",
    stairLine (q 0) (q 1) |>.named "d0", stairLine (q 2) (q 3) |>.named "d2",
    stepLine (p 2) (p 3) false |>.named "last", openEnd (p 3) |>.named "lastEnd",
    marker (p 2) .circle 6 .ink |>.named "lastStart",
    point (p 0) |>.named "visitor", point (q 0) |>.named "visitorBelow" ]

/-! ### What follows the tracked values -/

/-- What follows the tracked values: the radius `r`, the floor `u` of the lines, the color `wall` of
the lines, the part `strip` of the strip, the part `stair` of the stair in the inset, and the opacities
`window`, `comb`, `band`, `inset`, `number` and `inset2`. -/
def wallDerived : List ((String → Rat) → Elem Q2) :=
  let inWindow : Elem Q2 → Elem Q2 := fun e =>
    e.clip (.disk (.pt center) (rat2 rimAt)) |>.onLayer .background
  [ fun v => inWindow (showing (v "band") [bandTo (v "strip") 1]),
    fun v => inWindow (showing (v "comb")
      ((intsFrom (-2) 7).map fun k => combLineAt (lineAt (v "u") k) (v "wall") 1)),
    fun v => showing (v "band") [tag (at_ (19 / 20) (1 / 20)) "strip" .west (ink focusRole)],
    fun v => showing (v "window") [windowCircle center (rat2 (v "r" / 2))],
    fun v => showing (v "comb")
      [ tag (at_ (19 / 20) (21 / 25)) "lines of" .west,
        tag (at_ (19 / 20) (18 / 25)) (floorName (v "u" + 1 / 2).floor) .west ],
    fun v => showing (v "inset") [glass edgeSource
      [ bandTo 1 1, combLineAt (lineAt 0 0) (v "wall") 1,
        showing (v "stair") [walked leftFoot capPoint, middleMark (middleOf leftFoot capPoint)] ]
      [ tag (at_ (-27 / 20) (23 / 100)) "strip" ]],
    fun v => showing (v "inset2") [glass endSource
      [ stepLine (criticalPlace 2).1 forbiddenEnd false,
        windowCircle center (rat2 (v "r" / 2)), openEnd forbiddenEnd ]
      [ tag (at_ (-5 / 4) (4 / 25)) "in" .center (ink windowRole),
        tag (at_ (-31 / 20) (53 / 100)) "out" .center (ink windowRole) ]],
    fun v => showing (v "number") [decimal "" "r" (at_ (19 / 20) (39 / 50)) 4 "$r = " "$" .ink v] ]

/-! ### The moves -/

/-- The walker goes from one vertex to another above, and the climber from one shelf place to another,
while the named lines are drawn. -/
def goes (v w : Vertex) (a b : Spot) (lines : List String := []) (d : Rat := moveTime) : Clip Q2 :=
  allIn d ([ slide "walker" (vsub (positionAt w) (positionAt v)), slide "climber" (vsub b a) ] ++
    lines.map create)

/-- The step from `v` to `w` on the floors that they have. -/
def climbs (v w : Vertex) (lines : List String := []) (d : Rat := moveTime) : Clip Q2 :=
  goes v w (onFloor v) (onFloor w) lines d

/-- The step number `i` of the visit at the critical radius. -/
def visits (i : Nat) (lines : List String) : Clip Q2 :=
  let (p, q) := criticalPlace i
  let (p', q') := criticalPlace (i + 1)
  allIn moveTime ([slide "visitor" (vsub p' p), slide "visitorBelow" (vsub q' q)] ++
    lines.map create)

/-- The objects of the first step. -/
def starNames : List String :=
  (List.range 8).map (s!"star{·}") ++
    (List.range 5).flatMap (fun i => [s!"level{i}", s!"height{i}"]) ++ ["hub"]

/-- The objects of the shelves. -/
def shelfNames : List String := floors.flatMap fun m => [s!"shelf{m}", s!"name{m}"]

/-- The names of the parts of the whole walk in the window, and on the shelves. -/
def webNames : List String := (List.range layers.length).map webName

@[inherit_doc webNames]
def denNames : List String := (List.range layers.length).map (s!"den{·}")

/-- The numbers of the steps from the copy that leave the window. -/
def failNames : List String :=
  (List.range copyFails.length).flatMap fun i => [s!"fail{i}", s!"ring{i}"]

/-- The frame of the film. -/
def frameAt : Frame := { center := (-1 / 10, -3 / 4), height := 37 / 10, aspect := 35 / 37 }

/-- The turn by an eighth of the named objects about the center of the window. -/
def turnAll (ns : List String) : Clip Q2 := allIn 2 (ns.map (turnAbout · center (1 / 8)))

/-! ### The film -/

/-- **One wall per direction.** -/
def oneWall : Scene Q2 := withPoster (name := "count")
  { title := "One wall per direction"
    description := "Above, a circular window with a walk whose steps are eighths of a turn apart. \
      Below, nine shelves, the floors of the walk. On floor 0 the lines on which stairs stand miss \
      the strip in the middle of the window, so it is a wall. The walker still climbs from it, to a \
      small cap at the top of the window, and always comes back down to floor 0. When this visit is \
      not counted, the walk never passes the wall. At the critical radius a visit can climb two \
      floors."
    width := filmWidth
    frame := frameAt
    trackers := [("r", radiusAt), ("u", -2), ("wall", 0), ("strip", 0), ("stair", 0), ("window", 0),
      ("comb", 0), ("band", 0), ("inset", 0), ("inset2", 0), ("number", 0)]
    stage := heightStage ++ stairStage ++ lowerStage ++ capStage ++ webStage ++
      upperStage ++ [point (onFloor (approach.headD capPoint)) |>.named "climber"] ++ criticalStage ++ starStage
    derived := wallDerived.map tracking
    play :=
      [ lookAt (1 / 5, 0) (57 / 20) 0,
        beat "steps" "Eight steps, all of length 1. Watch only how far each one goes up or down."
          [ fadeIn "hub",
            allIn 1 (["star0", "star4"].map create ++ ["level2", "height2"].map fadeIn),
            allIn 1 (["star1", "star3", "star5", "star7"].map create ++
              ["level1", "height1", "level3", "height3"].map fadeIn),
            allIn 1 (["star2", "star6"].map create ++
              ["level0", "height0", "level4", "height4"].map fadeIn) ],
        beat "floors" "Count only the slanted steps: each is a stair to the next floor. Level and \
            upright steps stay on the floor."
          ([ allIn showTime (starNames.map fadeOut), lookBack frameAt 1,
             allIn showTime (set "window" 1 :: shelfNames.map fadeIn),
             allIn showTime [fadeIn "walker", fadeIn "climber"] ] ++
            approachSteps.zipIdx.map fun ((v, w), i) => climbs v w [s!"a{i}", s!"t{i}"]),
        beat "strip" "As in Chapter 4: the midpoints of stairs lie on evenly spaced lines. On floors \
            −2 and −1 one line falls in the strip."
          [ allIn 1 [set "band" 1 |>.during (1 / 10), set "strip" 1],
            allIn showTime [set "comb" 1], fadeIn "middle2", wait 2,
            allIn moveTime [set "u" (-1), fadeOut "middle2"], fadeIn "middle1" ],
        beat "wall" "In Chapter 4 the walker could go on only by stairs with midpoints in the strip. On \
            floor 0 both lines miss it, by 0.001 or less. So floor 0 should be a wall."
          [ allIn showTime (fadeOut "middle1" :: (List.range 4).flatMap fun i => [fadeOut s!"a{i}", fade s!"t{i}" (3 / 10)]),
            set "u" 0 |>.during moveTime, allIn showTime [set "inset" 1],
            together [create "wall", set "wall" 1, fadeIn "wallWord"] |>.during 1 ],
        beat "cap" "Yet a stair fits there. It leads to a tiny cap at the top of the window. (The cap \
            is drawn deeper than it is.)"
          [ allIn showTime [fadeIn "cap", fadeIn "capWord"],
            allIn 2 [set "stair" 1, climbs leftFoot capPoint ["up", "over1"]], fadeIn "middle" ],
        beat "through" "In Chapter 4 such a stair led to a dead end. Here the walker leaves the cap \
            by another stair, back to floor 0."
          [ allIn showTime [set "inset" 0], climbs capPoint rightFoot ["down", "over2"] ],
        beat "copy" "The only other way out of the cap is straight down, to a copy of it. From there \
            every step but the one back up leaves the window."
          [ climbs rightFoot capPoint [], allIn showTime [fadeIn "copy", fadeIn "copyWord"],
            climbs capPoint copyPoint ["drop"],
            lagged (1 / 4) ((List.range copyFails.length).map fun i =>
              seq [create s!"fail{i}" |>.during (3 / 5), fadeIn s!"ring{i}" |>.during (3 / 10)]) ],
        beat "count" "So every visit to the cap ends on the floor where it began. We do not count it \
            as a climb."
          [ allIn showTime (failNames.map fadeOut),
            allIn 1 ([ slide "climber" (vsub (onCounted copyPoint) (onFloor copyPoint)),
              fadeIn "ghost", fadeOut "over1", fadeOut "over2", fadeIn "ghostWord", fadeIn "flat" ]),
            goes copyPoint capPoint (onCounted copyPoint) (onCounted capPoint),
            goes capPoint leftFoot (onCounted capPoint) (onCounted leftFoot) ],
        beat "all" "All other stairs have their midpoints (squares) in the strip. So with this count \
            the walk never passes the wall. The dots are all its 64 places."
          [ allIn showTime (["walker", "climber", "up", "down", "drop", "middle", "ghost", "ghostWord",
              "flat", "copyWord"].map fadeOut ++ (List.range 4).map (fadeOut s!"t{·}")),
            lagged (1 / 4) ((webNames.zip denNames).map fun (a, b) =>
              together [fadeIn a, fadeIn b] |>.during (4 / 5)),
            allIn 1 [create "stairs", fadeIn "middles"] ],
        beat "heights" "The next wall down is floor −577. Between two walls there are only finitely \
            many floors, so only finitely many heights: here 15."
          [ allIn 1 [ set "comb" 0, set "band" 0, fadeOut "stairs", fadeOut "middles", fadeOut "cap",
              fadeOut "capWord", fadeOut "copy", lookAt (0, 0) (39 / 20) ],
            create "rows" ],
        beat "turn" "Turn the picture by an eighth, and the same is true again. The two heights \
            together fix a place."
          [ turnAll (webNames ++ ["rows"]), create "newRows", wait (1 / 2),
            allIn showTime (["ownRow", "ownNewRow", "one"].map fadeIn) ],
        beat "barely" "One stair must stay impossible: this one, up from the corner of the copy. It ends \
            just outside the window. (Cap and copy now have their true width.)"
          [ allIn showTime ((webNames ++ denNames ++ ["rows", "newRows", "ownRow", "ownNewRow", "one"]).map
              fadeOut),
            lookBack frameAt 1,
            allIn showTime (["trueCap", "trueCapWord", "trueCopy", "trueCopyWord"].map fadeIn),
            fadeIn "lastStart", create "last", fadeIn "lastEnd",
            allIn showTime [set "inset2" 1, set "number" 1] ],
        beat "critical" "At the critical radius, about 1.711, the rim reaches the end of this \
            stair."
          [ set "r" (2 * lastRim) |>.during 3 ],
        beat "climb" "Now a visit to the cap can end two floors higher, past the wall. So we can no \
            longer leave visits uncounted, and the argument fails."
          [ allIn showTime [set "inset2" 0],
            allIn showTime (["shelf2", "name2", "visitor", "visitorBelow"].map fadeIn),
            visits 0 ["c0", "d0"], visits 1 ["c1"], together [visits 2 ["c2", "d2"], fadeOut "last"] ] ] }

end TDCSGFigures.Films.OneWall

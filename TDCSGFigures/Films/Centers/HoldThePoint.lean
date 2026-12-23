/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Centers
import TDCSGFigures.Films.Style

/-!
# The film "Hold the point, move the disks"

The ten turns of the short walk (`r = 2.13`, `z = 0.86`), seen twice. Above, the disks stay and the
point turns. Below, each turn is undone by turning the whole picture back, so that the point stays
and the pair of centers moves. The centers that are met make a star of six, inside a circle about
the point, the window. Then the five arrows are carried to the five edges of the star, and the walk
counts how often it uses each.

Both pictures are drawn at half scale, so that the centers are at distance `1`. The left center of
the picture below starts at the origin. All places and all turns are exact, also between the keys.

## Main definitions

* `holdThePoint`: the film.
-/

namespace TDCSGFigures.Films.Centers

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Early

/-! ### Places -/

/-- The place of a center in the picture below. -/
def placeOf (n : Label) : Pt := (proj n).toReal

/-- The right center in the middle of the star. -/
def hubLabel : Label := #[1, 0, 0, 0, 0]

/-- The five left centers, in the order in which the walk meets them. -/
def leafLabels : List Label := [0, 1, 2, 3, 4].map (shift hubLabel · (-1))

/-- The point that is held. -/
def heldPoint : Pt := spot shortX 0

/-- The radius of the disks at half scale, which is the radius of the window. -/
def halfRadius : Num := num (radius / 2)

/-- The place of the origin of the picture above. -/
def upper : Pt := spot 0 (5 / 2)

/-- A center of a disk of the picture above. -/
def upperCenter (l : Letter) : Pt := vadd upper (match l with
  | .a | .aInv => middle
  | .b | .bInv => spot 1 0)

/-- The place of the point in the picture above after `i` letters, by the frames of the word. -/
def upperPlace (i : Nat) : Pt :=
  let y := place (pointOf shortX ((frames radiusSq shortX shortWord).getD i default))
  vadd upper (vsmul (num (1 / 2)) (vadd y (spot 1 0)))

/-- The turns of the point in the picture above, a fifth of a turn clockwise for each letter. -/
def upperTurns : List (Pt × Turn) := shortWord.map fun l => (upperCenter l, l.turns)

/-! ### The objects -/

/-- The word, as three rows of letters: the moves about the right, the left and the right center. -/
def letterPlace (i : Nat) : Pt :=
  let (row, column) := if i < 2 then (0, i) else if i < 7 then (1, i - 2) else (2, i - 7)
  spot (243 / 100 + column * 21 / 100) (292 / 100 - row * 2 / 5)

/-- The letter number `i` of the word, in the color of its disk. -/
def letterTag (i : Nat) (l : Letter) : Elem Num :=
  tag (letterPlace i) s!"${l.text}$" .base (ink (if l == .a then leftRole else rightRole))
    |>.textSize 15 |>.named s!"letter{i}"

/-- The bar under the letter that is played. -/
def letterBar : Elem Num :=
  let p := vsub (letterPlace 0) (spot 0 (2 / 25))
  segment (.pt (vsub p (spot (7 / 100) 0))) (.pt (vadd p (spot (7 / 100) 0)))
    |>.stroke (ink focusRole) |>.width 3 |>.named "bar"

/-- The dark dot of a point, smaller than a center, since the point starts near a right center. -/
def smallPoint (p : Pt) : Elem Num := marker p .circle 7 .ink

/-- The halo of a point. -/
def pointHalo (p : Pt) : Elem Num :=
  region (marker p .circle 17 (ink focusRole)) (ink focusRole) (3 / 10)

/-- The hand of a disk, from its center `c` to its edge, which shows how the disk turns: to the left
of a left center and to the right of a right one. -/
def handOf (l : Letter) (c : Pt) : Elem Num :=
  let v : Pt := if l == .a then (-halfRadius, num 0) else (halfRadius, num 0)
  segment (.pt c) (.pt (vadd c v)) |>.stroke (ink (if l == .a then leftRole else rightRole))

/-- The picture above: the two disks, their centers and the point. The path of the point is a circle
just inside the edge of the left disk. The halo of the point carries the trail and is under the
edges, so that both lines are seen. -/
def upperStage : List (Elem Num) :=
  [ region (disk (.pt (upperCenter .a)) halfRadius) (ink leftRole) (1 / 8) |>.named "tintA",
    region (disk (.pt (upperCenter .b)) halfRadius) (ink rightRole) (1 / 8) |>.named "tintB",
    pointHalo (upperPlace 0) |>.named "glow",
    disk (.pt (upperCenter .a)) halfRadius |>.stroke (ink leftRole) |>.named "upA",
    disk (.pt (upperCenter .b)) halfRadius |>.stroke (ink rightRole) |>.named "upB",
    handOf .a (upperCenter .a) |>.named "handA", handOf .b (upperCenter .b) |>.named "handB",
    leftCenter (upperCenter .a) |>.named "upLeft",
    rightCenter (upperCenter .b) |>.named "upRight",
    smallPoint (upperPlace 0) |>.named "walker" ] ++
  shortWord.zipIdx.map (fun (l, i) => letterTag i l) ++ [letterBar]

/-- The edge of the star at the left center number `j`. -/
def starEdge (j : Nat) : Elem Num :=
  stepLine (placeOf (leafLabels.getD j default)) (placeOf hubLabel) |>.named s!"edge{j}"

/-- The four places outside the window at which the right center stops. -/
def outsidePlaces : List Label := swungPlaces.take 4

/-- The picture below. -/
def lowerStage : List (Elem Num) :=
  let turning := placeOf (leafLabels.getD 2 default)
  [ disk (.pt middle) halfRadius |>.stroke (ink leftRole) |>.named "diskA",
    disk (.pt (placeOf hubLabel)) halfRadius |>.stroke (ink rightRole) |>.named "diskB",
    handOf .a middle |>.named "handBelowA",
    handOf .b (placeOf hubLabel) |>.named "handBelowB",
    windowCircle heldPoint halfRadius |>.named "window",
    tag (spot (-1 / 25) (-79 / 100)) "window" .east (ink windowRole) |>.named "windowWord",
    pointHalo heldPoint |>.named "halo" ] ++
  outsidePlaces.zipIdx.map (fun (n, i) =>
    stepLine turning (placeOf n) false |>.named s!"out{i}") ++
  (List.range 5).map starEdge ++
  [ stepLine (placeOf (leafLabels.getD 1 default)) (placeOf hubLabel) |>.named "rod" ] ++
  outsidePlaces.zipIdx.map (fun (n, i) => openEnd (placeOf n) |>.named s!"ring{i}") ++
  leafLabels.zipIdx.map (fun (n, j) => leftCenter (placeOf n) |>.named s!"leaf{j}") ++
  [ rightCenter (placeOf hubLabel) |>.named "hub",
    leftCenter middle |>.named "left", rightCenter (placeOf hubLabel) |>.named "right",
    smallPoint heldPoint |>.named "held" ]

/-! ### The arrows and the counters -/

/-- The left center from which the five arrows are shown. -/
def legend : Pt := spot (1 / 5) (127 / 50)

/-- The arrow `ζʲ` from `p`, with room for a center at both ends. -/
def arrowFrom (p : Pt) (j : Nat) : Elem Num :=
  arrow (.pt p) (.pt (vadd p (arrow5 j))) |>.shorten 6 6 |>.stroke (ink focusRole) |>.width 2

/-- The five arrows with their names, and the copies that go to the edges of the star. -/
def arrowStage : List (Elem Num) :=
  (List.range 5).flatMap (fun j =>
    [ arrowFrom legend j |>.named s!"arrow{j}",
      tag (vadd legend (vsmul (num (113 / 100)) (arrow5 j))) s!"$\\zeta^{j}$" .center
        (ink focusRole) |>.named s!"zeta{j}",
      arrowFrom legend j |>.named s!"copy{j}" ]) ++
  [leftCenter legend |>.named "legend"]

/-- The place of the counter number `j`. -/
def counterPlace (j : Nat) : Pt := spot (176 / 100 + j * 37 / 100) (61 / 25)

/-- A label as a formula. -/
def labelText (n : Label) : String :=
  "$(" ++ ",".intercalate (n.toList.map toString) ++ ")$"

/-- The values that the counter number `j` takes on the walk, each once. -/
def counterValues (j : Nat) : List Int := (shortWalk.map (·.getD j 0)).eraseDups

/-- The numbers of the counter number `j`. -/
def counterStage (j : Nat) : List (Elem Num) :=
  tag (vadd (counterPlace j) (spot 0 (3 / 10))) s!"$n_{j}$" .base (ink quietRole)
      |>.named s!"counter{j}" |> fun head =>
    head :: (counterValues j).map fun v =>
      tag (counterPlace j) s!"${v}$" .base |>.textSize 16 |>.named s!"value{j}v{v.natAbs}"

/-- The names of the left centers, with the side on which they stand. -/
def leafNames : List (Elem Num) :=
  let sides : List (Pt × Anchor) :=
    [ (spot (-6 / 25) 0, .east), (spot (-1 / 5) (-1 / 4), .center), (spot (13 / 100) 0, .west),
      (spot (13 / 100) 0, .west), (spot (-1 / 5) (6 / 25), .center) ]
  (leafLabels.zip sides).zipIdx.map fun ((n, v, a), j) =>
    tag (vadd (placeOf n) v) (labelText n) a |>.named s!"name{j}"

/-- The bar under the counter that changes, the ring around the present center, and the names. -/
def countStage : List (Elem Num) :=
  let p := vsub (counterPlace 0) (spot 0 (1 / 10))
  (List.range 5).flatMap counterStage ++ leafNames ++
  [ tag (vadd (placeOf hubLabel) (spot (9 / 50) 0)) (labelText hubLabel) .west |>.textSize 12
      |>.named "nameHub",
    segment (.pt (vsub p (spot (11 / 100) 0))) (.pt (vadd p (spot (11 / 100) 0)))
      |>.stroke (ink focusRole) |>.width 3 |>.named "counterBar",
    node "here" "" |>.pos (.pt middle) |>.shape .circle |>.innerSep 0 |>.minSize 17 17
      |>.stroke .ink |>.width (5 / 2) ]

/-! ### The clips -/

/-- The letter number `i`: above the point turns, and below the other center turns back about the
one that acts. The bar goes to the letter. -/
def playLetter (i : Nat) (d : Rat := moveTime) : Clip Num :=
  let l := shortWord.getD i .b
  let f := (frames radiusSq shortX shortWord).getD i default
  let c := placeOf (pivot l f)
  let moving := if l == .a then "right" else "left"
  seq
    [ if i = 0 then fadeIn "bar" |>.during (3 / 10) else
        slide "bar" (vsub (letterPlace i) (letterPlace (i - 1))) |>.during (3 / 10),
      allIn d [ turnAbout "glow" (upperCenter l) l.turns,
        turnAbout "walker" (upperCenter l) l.turns,
        turnAbout (if l == .a then "handA" else "handB") (upperCenter l) l.turns,
        turnAbout moving c (-l.turns), turnAbout "rod" c (-l.turns) ] ]

/-- The left center number `j` stays, with its edge. -/
def keepLeaf (j : Nat) : Clip Num :=
  allIn (3 / 10) [fadeIn s!"leaf{j}", fadeIn s!"edge{j}"]

/-- The step number `i` of the walk through the star: the ring goes on, and one counter changes. -/
def countStep (i : Nat) (d : Rat := 9 / 10) : Clip Num :=
  let n := shortWalk.getD i default
  let m := shortWalk.getD (i + 1) default
  let moved := fun (i : Nat) => ((shortMoves.getD i none).getD (0, 0)).1
  let j := moved i
  let bar : List (Clip Num) := if i = 0 || moved (i - 1) == j then [] else
    [slide "counterBar" (vsub (counterPlace j) (counterPlace (moved (i - 1)))) |>.during (3 / 10)]
  seq (bar ++
    [ slide "here" (vsub (placeOf m) (placeOf n)) |>.during d,
      allIn (3 / 10) [ fadeOut s!"value{j}v{(n.getD j 0).natAbs}",
        fadeIn s!"value{j}v{(m.getD j 0).natAbs}" ] ])

/-- The objects of the picture above, which leaves when the arrows come. -/
def upperNames : List String :=
  ["tintB", "handA", "handB", "upA", "upB", "upLeft", "upRight", "glow", "walker",
      "glow-trail", "bar"] ++
    (List.range 10).map fun i => s!"letter{i}"

/-- The frame of the film. -/
def holdFrame : Scene.Frame :=
  { center := (111 / 100, 21 / 25), height := 144 / 25, aspect := 6 / 7 }

/-- **Hold the point, move the disks.** -/
def holdThePoint : Scene Num := withPoster (name := "star")
  { title := "Hold the point, move the disks"
    description := "Above, two overlapping disks stay and a point is carried around by ten turns, \
      first a little, then once round, then a little again. Below, the same ten turns are drawn \
      with the point held still: now the centers of the disks move, and they are a star of six \
      dots inside a circle around the point. Five arrows of length one lie on the five edges of \
      the star, and five counters record how often a walk along the star uses each arrow."
    width := filmWidth
    frame := holdFrame
    stage := upperStage ++ lowerStage ++ arrowStage ++ countStage
    trails := [keepTrail "glow"]
    play :=
      [ beat "twice" "Two disks and a point, drawn twice."
          [ allIn showTime (["upA", "upLeft", "upB", "upRight", "handA", "handB",
              "glow", "walker"].map fadeIn),
            allIn showTime (["diskA", "left", "diskB", "handBelowA",
              "handBelowB", "right", "halo", "held"].map fadeIn) ],
        beat "turn" "The first move, $b$, turns the right disk by a fifth, clockwise. The point \
            goes with it."
          [ allIn showTime ("tintB" :: "bar" :: (List.range 10).map (s!"letter{·}") |>.map fadeIn),
            allIn 2 (["glow", "walker", "handB"].map (turnAbout · (upperCenter .b) (-1 / 5)) ++
              ["held", "halo", "handBelowB"].map (turnAbout · (placeOf hubLabel) (-1 / 5))) ],
        beat "back" "Below, turn the whole picture back. The point is where it was. The left \
            center has moved instead."
          [ allIn 2 (["held", "halo", "handBelowA", "handBelowB", "left",
              "diskA"].map
              (turnAbout · (placeOf hubLabel) (1 / 5))) ],
        beat "window" "A disk can turn the point only when its center lies in this circle around \
            the point, which is as large as a disk. We call the circle the window."
          [ create "window" |>.during moveTime, fadeIn "windowWord",
            allIn showTime (["diskA", "diskB", "handBelowA",
              "handBelowB"].map fadeOut) ],
        beat "keep" "Now the same move again, in one go. Below, we keep every center that \
            lies in the window."
          [ keepLeaf 0, allIn (3 / 10) [fadeIn "rod", keepLeaf 1],
            playLetter 1 (9 / 5), keepLeaf 2 ],
        beat "swing" "Five moves $a$ turn the left disk. Its center stays, and the right center \
            swings once around it. Four of its five places are outside the window. The gold line \
            is the path of the point."
          ([ allIn showTime [fadeOut "tintB", fadeIn "tintA", fadeIn "hub"] ] ++
            (List.range 5).flatMap fun k =>
              playLetter (2 + k) :: if k < 4 then
                [allIn (3 / 10) [fadeIn s!"ring{k}", fadeIn s!"out{k}"]] else []),
        beat "star" "Three more moves $b$. The ten turns above are a walk through six \
            centers below."
          ([ allIn showTime ([fadeOut "tintA", fadeIn "tintB"] ++
              (List.range 4).flatMap fun k => [fadeOut s!"ring{k}", fadeOut s!"out{k}"]),
             playLetter 7, keepLeaf 3, playLetter 8, keepLeaf 4, playLetter 9 ]),
        beat "arrows" "Every step from a left center to a right one is one of these five arrows, \
            all of length 1."
          [ allIn showTime ((upperNames ++ ["held", "halo", "rod", "left", "right"]).map fadeOut),
            fadeIn "legend",
            lagged (1 / 2) ((List.range 5).map fun j =>
              seq [create s!"arrow{j}" |>.during (4 / 5), fadeIn s!"zeta{j}" |>.during (3 / 10)]) ],
        beat "match" "Each edge of the star is one of the arrows, and each arrow occurs once."
          [ lagged (3 / 4) ((List.range 5).map fun j =>
              seq [ fadeIn s!"copy{j}" |>.during (1 / 5),
                slide s!"copy{j}" (vsub (placeOf (leafLabels.getD j default)) legend) ]) ],
        beat "count" "Give each arrow a counter. A step forward along the arrow adds 1 to it, and \
            a step backward takes 1 away."
          [ allIn showTime ("counterBar" :: "here" :: (List.range 5).flatMap
              (fun j => [s!"counter{j}", s!"value{j}v0"]) |>.map fadeIn),
            fadeIn "name0", wait (1 / 2), countStep 0 (7 / 5), fadeIn "nameHub", wait (1 / 2),
            countStep 1 (7 / 5), fadeIn "name1" ],
        beat "names" "The five counts are the name of a center. Back at the start, all of them \
            are 0 again."
          ([1, 2, 3].flatMap (fun j =>
              [countStep (2 * j), countStep (2 * j + 1), fadeIn s!"name{j + 1}"]) ++
            [countStep 8, countStep 9]) ] }

end TDCSGFigures.Films.Centers

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Front
import TDCSGFigures.Films.FrontAndTwoDisks.Turning
import TDCSGFigures.Films.Walls.TipAndLine

/-!
# The film "One more place"

The point `0` in two disks that grow. At the radius `1.5` the left disk turns five times and then the
right one, which shows its 9 places. At the radii `1.95`, `2.05` and `2.1` the places are the exact
orbit, with 71, 151 and 801 points. At the last radius, less than `10⁻⁹` below the critical one, the
film adds the places of the infinite orbit at the critical radius, layer by layer from `0` in the
center graph, up to the first 35 layers.

New places come in parts, and the number above the disks is at each moment the number of places on
screen. While the disks grow, no place comes; the radii between are those that the number by the
line says.

## Main definitions

* `onePlaceMore`: the film.
-/

namespace TDCSGFigures.Films.Front

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early

/-! ### The places in parts -/

/-- How many layers of the infinite orbit are drawn. -/
def layerCount : Nat := 35

/-- The places at the critical radius that are drawn, without those at `2.1`. -/
def lastPlaces : List Zeta5 :=
  newPoints (keySet ((labels (21 / 10)).flatMap placesOf))
    ((criticalLayers layerCount).flatten.flatMap placesOf)

/-- The list in `n` parts of nearly equal length. -/
def inParts {α : Type} (n : Nat) (l : List α) : List (List α) :=
  (List.range n).map fun i => (l.take (l.length * (i + 1) / n)).drop (l.length * i / n)

/-- The new places of the steps after the first radius, each in the parts in which they come. -/
def stages : List (List (List Zeta5)) :=
  [ inParts 3 (newPlaces (3 / 2) (39 / 20)), inParts 3 (newPlaces (39 / 20) (41 / 20)),
    inParts 6 (newPlaces (41 / 20) (21 / 10)), inParts 12 lastPlaces ]

/-- The parts with their numbers: that of the step, that of the part, and the number of places on
screen when the part has come. -/
def parts : List (Nat × Nat × List Zeta5 × Nat) :=
  let flat := stages.zipIdx.flatMap fun (ps, s) => ps.zipIdx.map fun (p, i) => (s, i, p)
  (flat.foldl (fun (out, total) (s, i, p) =>
    ((s, i, p, total + p.length) :: out, total + p.length)) ([], 9)).1.reverse

/-- The places on the way of the word `openingWord`, after each letter. -/
def openingPath : List Pt :=
  (trace (rat (9 / 4)) openingWord origin).map fun z => place (.ofZeta z)

/-- The letters after which the point is at a place where it has not been. -/
def openingNew : List Nat := [0, 1, 2, 3, 5, 6, 7, 8]

/-! ### The picture -/

/-- The frame of the film. -/
def placeFrame : Frame := { center := (0, -2 / 5), height := 61 / 10, aspect := 66 / 61 }

/-- A part of the places: a dot of the radius `d` for each, in the color of what is new. -/
def cloud (zs : List Zeta5) (d : Rat) : Elem Num :=
  scope (zs.map fun z => disk (.pt (place (.ofZeta z))) (num d))
    |>.paint (.flat (ink focusRole) true) |>.noStroke

/-- The words with the number of places. -/
def countWords (n : Nat) : Elem Num :=
  tag (spot 0 (47 / 20)) s!"{n} places" .base |>.textSize 17

/-- The height of the line of the radii. -/
def lineY : Rat := -14 / 5

/-- The place of the radius `r` on the line of the radii. -/
def onLine (r : Rat) : Pt := spot (-29 / 10 + (r - 7 / 5) * 23 / 5) lineY

/-- The radii at which the film rests, the last one just below the critical radius. -/
def rests : List Rat := [3 / 2, 39 / 20, 41 / 20, 21 / 10, Walls.lastRadius]

/-- The disks grow from the rest number `i` to the next one, and the mark on the line goes along. -/
def growFromRest (i : Nat) (d : Rat := 8 / 5) : Clip Num :=
  let r := rests.getD i 1
  let r' := rests.getD (i + 1) 1
  together
    [ scaleAbout "left" (discCentre .a) (r' / r), scaleAbout "right" (discCentre .b) (r' / r),
      slide "radiusMark" (vsub (onLine r') (onLine r)), set "r" r' ] |>.during d

/-- The parts of the step `s` come, one after the other, each with its number. -/
def arrive (s : Nat) (d : Rat) : List (Clip Num) :=
  (parts.zipIdx.filter (·.1.1 == s)).map fun (_, k) =>
    seq [ together [fadeIn s!"cloud{k}" |>.during d, vanish s!"count{k}", appear s!"count{k + 1}"] ]

/-- The names of the marks of the first nine places. -/
def firstMarks : List String := "place" :: openingNew.map fun i => s!"place{i}"

/-- The names of the parts that come in the step `s`. -/
def cloudsOf (s : Nat) : List String :=
  (parts.zipIdx.filter (·.1.1 == s)).map fun (_, k) => s!"cloud{k}"

/-- The marks `ns` are no longer new and take the color of the text. -/
def settle (ns : List String) : Clip Num :=
  together (ns.map (paint · .ink)) |>.during showTime

/-- The disk of the letter `l` turns five times and carries the point, which leaves a mark at each new
place. -/
def fiveTurns (l : Letter) (first : Nat) (d : Rat) : List (Clip Num) :=
  let w := if l == .a then "wheelA" else "wheelB"
  [fadeIn w] ++ (List.range 5).flatMap (fun i =>
    [ together ([w, "walker"].map fun n => turnAbout n (discCentre l) fifth) |>.during
        (if i == 0 then 2 * d else d),
      if first + i ∈ openingNew then fadeIn s!"place{first + i}" |>.during (1 / 5)
      else wait (1 / 5) ]) ++ [fadeOut w]

/-- **One more place.** -/
def onePlaceMore : Scene Num := withPoster (name := "critical")
  { title := "One more place"
    description := "Two overlapping disks that can turn by fifths, and a point in the middle. At the \
      radius 1.5 the turns bring it to 9 places. As the disks grow the places become 71, 151 and \
      801, and at about 2.149 they keep coming without end. A line of the radii below shows \
      where the finite part ends."
    width := filmWidth
    frame := placeFrame
    trackers := [("r", 3 / 2), ("number", 0)]
    stage :=
      [ wheel .a (3 / 2) 0 |>.named "wheelA", wheel .b (3 / 2) 10 |>.named "wheelB",
        lensTint (3 / 2) |>.named "lens",
        disk (.pt (discCentre .a)) (num (3 / 2)) |>.stroke (ink leftRole) |>.width (8 / 5)
          |>.named "left",
        disk (.pt (discCentre .b)) (num (3 / 2)) |>.stroke (ink rightRole) |>.width (8 / 5)
          |>.named "right",
        leftCenter (discCentre .a) |>.named "leftCenter",
        rightCenter (discCentre .b) |>.named "rightCenter" ] ++
      parts.zipIdx.map (fun ((s, _, zs, _), k) =>
        cloud zs (if s < 2 then 1 / 32 else 1 / 45) |>.named s!"cloud{k}") ++
      openingNew.map (fun i =>
        landing (openingPath.getD (i + 1) middle) |>.named s!"place{i}") ++
      [ landing middle |>.named "place", point middle |>.named "walker",
        countWords 9 |>.named "count0" ] ++
      parts.zipIdx.map (fun ((_, _, _, n), k) => countWords n |>.named s!"count{k + 1}") ++
      [ tag (spot 0 (47 / 20)) "infinitely many places" .base |>.textSize 17 |>.named "endless",
        segment (.pt (onLine (7 / 5))) (.pt (onLine (133 / 50))) |>.faint |>.width (6 / 5)
          |>.named "axis",
        segment (.pt (onLine (7 / 5))) (.pt (onLine Walls.lastRadius)) |>.stroke (ink finiteRole)
          |>.width 3 |>.named "finite",
        arrow (.pt (onLine Walls.lastRadius)) (.pt (onLine (133 / 50)))
          |>.stroke (ink infiniteRole) |>.width 4 |>.named "infinite",
        tag (vadd (onLine (177 / 100)) (spot 0 (-3 / 25))) "every point: finite" .north
          (ink finiteRole) |>.named "finiteWords",
        tag (vadd (onLine (241 / 100)) (spot 0 (-3 / 25))) "some point: infinite" .north
          (ink infiniteRole) |>.named "infiniteWords",
        marker (onLine (3 / 2)) .circle 9 .ink |>.named "radiusMark",
        tag (vadd (onLine Walls.lastRadius) (spot 0 (4 / 25))) "$r \\approx 2.149$" .base
          |>.named "criticalWords" ]
    derived :=
      [ tracking fun v => showing (v "number")
          [decimal "radius" "r" (vadd (onLine (v "r")) (spot (-2 / 5) (6 / 25))) 2 "$r = " "$" .ink v] ]
    play :=
      [ beat "start" "Two disks overlap. A point sits where both can reach it."
          [ together [create "left", create "right"],
            together [fadeIn "lens", fadeIn "walker"], wait (3 / 5),
            together [fadeOut "lens", fadeIn "place"] ],
        beat "left" "Each disk can be turned by a fifth of a turn. A turn carries only what is inside \
            that disk."
          (fiveTurns .a 0 (9 / 10)),
        beat "right" "The other disk adds four more places. At this radius the point can reach 9 places \
            and no more."
          (fiveTurns .b 5 (7 / 10) ++ [fadeIn "count0"]),
        beat "grow1" "Larger disks give the point more places: 71 at radius 1.95."
          ([ fadeOut "walker", together [fadeIn "axis", fadeIn "radiusMark", set "number" 1]
              |>.during showTime,
             together [settle firstMarks, growFromRest 0] ] ++ arrive 0 (3 / 5)),
        beat "grow2" "At radius 2.05 there are 151."
          ([together [settle (cloudsOf 0), growFromRest 1]] ++ arrive 1 (3 / 5)),
        beat "grow3" "At radius 2.1 there are 801."
          ([together [settle (cloudsOf 1), growFromRest 2]] ++ arrive 2 (3 / 5)),
        beat "critical" "At radius 2.149 the list never ends. However many places are found, there is \
            always one more."
          ([ together [settle (cloudsOf 2), set "number" 0 |>.during (3 / 10)], growFromRest 3,
             fadeIn "criticalWords" ] ++ arrive 3 (1 / 2) ++
            [together [fadeOut "count24", fadeIn "endless"]]),
        beat "line" "Below this radius every point has finitely many places. From it on, some point has \
            infinitely many."
          [ allIn 1 ([ "left", "right", "leftCenter", "rightCenter" ].map
              (fade · (3 / 10)) ++ firstMarks.map (fade · (3 / 10)) ++
              (List.range parts.length).map (fun k => fade s!"cloud{k}" (3 / 10)) ++
              [fadeOut "endless"]),
            together [create "finite", fadeIn "finiteWords"],
            together [create "infinite", fadeIn "infiniteWords"] ] ] }

end TDCSGFigures.Films.Front

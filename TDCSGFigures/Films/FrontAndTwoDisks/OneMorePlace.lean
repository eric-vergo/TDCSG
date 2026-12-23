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
screen. While the disks grow, no place comes. In the last step the picture is dimmed, and the marks of
the first nine places give way to dots like the others, since those near them would show through.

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
def placeFrame : Frame := filmFrame (0, -2 / 5) (33 / 5) 482

/-- A part of the places as one region in the color of what is new: for each place a circle of the
diameter `d` points. Its center is less than `2⁻¹⁵` from the place. The region is one shape of the
file, which fades and is painted as a whole: a page cannot play thousands of shapes that fade each by
itself. -/
def cloud (zs : List Zeta5) (d : Rat) : Elem Num :=
  let r := d / 2 * (placeFrame.aspect * placeFrame.height) / filmWidth
  draw (.segs (zs.map fun z =>
      let p := place (.ofZeta z)
      let x := shortened p.1
      let y := shortened p.2
      .circle (.pt (spot x y)) (.pt (spot (x + r) y))))
    |>.paint (.flat (ink focusRole) true) |>.noStroke

/-- The opacity of the picture in the last step, behind the line of the radii. -/
def dimmed : Rat := 3 / 10

/-- The point that is followed, in the look of `point`, drawn as disks of the plane. A disk of the plane
turns with its center, which the writer follows as one turn; a mark of a fixed size only slides, and
its way is followed by samples. -/
def traveler : Elem Num :=
  scope
    [ region (disk (.pt middle) (num (13 / 64))) (ink focusRole) (3 / 10),
      disk (.pt middle) (num (13 / 128)) |>.paint (.flat .ink true) |>.stroke .page |>.width 1 ]

/-- The words with the number of places. -/
def countWords (n : Nat) : Elem Num :=
  tag (spot 0 (47 / 20)) s!"{n} places" .base |>.textSize 17

/-- The height of the line of the radii. -/
def lineY : Rat := -14 / 5

/-- The place of the radius `r` on the line of the radii. -/
def onLine (r : Rat) : Pt := spot (-29 / 10 + (r - 7 / 5) * 23 / 5) lineY

/-- The words with the radius at each rest. -/
def radiusWords : List String :=
  ["$r = 1.5$", "$r = 1.95$", "$r = 2.05$", "$r = 2.1$", "$r \\approx 2.149$"]

/-- The radii at which the film rests, the last one just below the critical radius. -/
def rests : List Rat := [3 / 2, 39 / 20, 41 / 20, 21 / 10, Walls.lastRadius]

/-- The disks grow from the rest number `i` to the next one, and the mark on the line goes along. The
words with the radius leave before and come after. A radius that runs would make the film
far slower to write. -/
def growFromRest (i : Nat) (d : Rat := 8 / 5) : Clip Num :=
  let r := rests.getD i 1
  let r' := rests.getD (i + 1) 1
  seq
    [ fadeOut s!"radius{i}" |>.during (3 / 10),
      together
        [ scaleAbout "left" (discCentre .a) (r' / r), scaleAbout "right" (discCentre .b) (r' / r),
          slide "radiusMark" (vsub (onLine r') (onLine r)) ] |>.during d,
      fadeIn s!"radius{i + 1}" |>.during (3 / 10) ]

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
        cloud zs (if s < 2 then 37 / 10 else 27 / 10) |>.named s!"cloud{k}") ++
      openingNew.map (fun i =>
        landing (openingPath.getD (i + 1) middle) |>.named s!"place{i}") ++
      [ cloud (places (3 / 2)) (27 / 10) |>.paint (.flat .ink true) |>.opacity dimmed |>.named "firstDots",
        landing middle |>.named "place", traveler |>.named "walker",
        countWords 9 |>.named "count0" ] ++
      parts.zipIdx.map (fun ((_, _, _, n), k) => countWords n |>.named s!"count{k + 1}") ++
      [ tag (spot 0 (47 / 20)) "infinitely many places" .base |>.textSize 17 |>.named "endless",
        segment (.pt (onLine (7 / 5))) (.pt (onLine (133 / 50))) |>.faint |>.width (6 / 5)
          |>.named "axis",
        segment (.pt (onLine (7 / 5))) (.pt (onLine Walls.lastRadius)) |>.stroke (ink finiteRole)
          |>.width (3 / 2) |>.named "finite",
        arrow (.pt (onLine Walls.lastRadius)) (.pt (onLine (133 / 50)))
          |>.stroke (ink infiniteRole) |>.width (9 / 2) |>.named "infinite",
        tag (vadd (onLine (177 / 100)) (spot 0 (-3 / 25))) "every point: finite" .north
          (ink finiteRole) |>.named "finiteWords",
        tag (vadd (onLine (241 / 100)) (spot 0 (-3 / 25))) "some point: infinite" .north
          (ink infiniteRole) |>.named "infiniteWords",
        marker (onLine (3 / 2)) .circle 9 .ink |>.named "radiusMark" ] ++
      (rests.zip radiusWords).zipIdx.map fun ((r, words), i) =>
        tag (vadd (onLine r) (spot 0 (6 / 25))) words .base |>.named s!"radius{i}"
    play :=
      [ beat "start" "Two disks overlap. A point sits where both can reach it."
          [ together [create "left", create "right"],
            together [fadeIn "lens", fadeIn "walker"], wait (3 / 5),
            together [fadeOut "lens", fadeIn "place"] ],
        beat "left" "Each disk can be turned by a fifth of a turn. A turn carries only what is inside \
            that disk."
          (fiveTurns .a 0 (9 / 10)),
        beat "right" "The other disk adds four more places. At radius 1.5 the point can reach 9 places \
            and no more."
          (fiveTurns .b 5 (7 / 10) ++
            [together [fadeIn "count0", fadeIn "axis", fadeIn "radiusMark", fadeIn "radius0"]]),
        beat "grow1" "Larger disks give the point more places: 71 at radius 1.95."
          ([fadeOut "walker", together [settle firstMarks, growFromRest 0]] ++ arrive 0 (3 / 5)),
        beat "grow2" "At radius 2.05 there are 151."
          ([together [settle (cloudsOf 0), growFromRest 1]] ++ arrive 1 (3 / 5)),
        beat "grow3" "At radius 2.1 there are 801."
          ([together [settle (cloudsOf 1), growFromRest 2]] ++ arrive 2 (3 / 5)),
        beat "critical" "At radius 2.149 the list never ends. However many places are found, there is \
            always one more."
          ([together [settle (cloudsOf 2), growFromRest 3]] ++ arrive 3 (1 / 2) ++
            [together [fadeOut "count24", fadeIn "endless"]]),
        beat "line" "Below this radius every point has finitely many places. From it on, some point has \
            infinitely many."
          [ allIn 1 ([ "left", "right", "leftCenter", "rightCenter" ].map
              (fade · dimmed) ++ firstMarks.map fadeOut ++
              (List.range parts.length).map (fun k => fade s!"cloud{k}" dimmed) ++
              [fadeIn "firstDots", fadeOut "endless"]),
            together [create "finite", fadeIn "finiteWords"],
            together [fadeIn "infinite", fadeIn "infiniteWords"] ] ] }

end TDCSGFigures.Films.Front

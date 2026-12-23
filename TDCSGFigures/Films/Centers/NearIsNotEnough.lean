/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Centers
import TDCSGFigures.Films.Style

/-!
# The film "Near is not enough"

Six walks of unit steps from the start, forward and backward in turn, each with its five counters.
The counts grow, and the ends of the walks come nearer to the start on one line, each `1/φ ≈ 0.618`
times as far as the one before. The last two steps put the six places and their names side by side,
and enlarge the neighborhood of the start by `φ⁵ ≈ 11`: the picture is the same, with larger counts.

The first six labels are `nearLabels`, and the rule `nₖ₊₂ = nₖ - nₖ₊₁` gives the others. All places
and steps are exact. The picture is enlarged by one factor `φ` at a time. The place of each label
then becomes the place that the label before it had, so the stems stay and the names move on. A much
smaller circle about the start grows with the picture until it is as large as the first one was.

## Main definitions

* `labelAt`: the label number `k`.
* `nearIsNotEnough`: the film.
-/

namespace TDCSGFigures.Films.Centers

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples

/-! ### The labels and their walks -/

/-- The difference of two labels. -/
def labelSub (n m : Label) : Label := (n.toList.zipWith (· - ·) m.toList).toArray

/-- The labels number `k` and `k + 1` by the rule `nₖ₊₂ = nₖ - nₖ₊₁`. -/
def labelPair : Nat → Label × Label
  | 0 => (#[0, 1, -1, -1, 1], #[2, -1, 0, 0, -1])
  | k + 1 => let (n, m) := labelPair k; (m, labelSub n m)

/-- The label number `k`. -/
def labelAt (k : Nat) : Label := (labelPair k).1

/-- The first six are the labels of the examples, and the others continue the places: each place is
`1/φ` times the one before. -/
theorem labelAt_spec :
    (List.range 6).map labelAt = nearLabels ∧
      (List.range 18).all (fun k => weight (labelAt k) == 0 &&
        proj (labelAt (k + 1)) == phiInv * proj (labelAt k)) = true := by
  decide +kernel

/-- The place of the label number `k`. -/
def nearPlace (k : Nat) : Pt := (proj (labelAt k)).toReal

/-- The labels that the walk number `k` meets. -/
def nearWalk (k : Nat) : List Label := walkFrom zeroLabel (nearPaths.getD k [])

/-- The time in which the walk number `k` is drawn. -/
def walkTime (k : Nat) : Rat := [18 / 5, 3, 4, 9 / 2, 11 / 2, 7].getD k 1

/-! ### The objects -/

/-- The place of the counter number `j`. -/
def nearCounter (j : Nat) : Pt := spot (-17 / 20 + j * 11 / 25) (31 / 20)

/-- A small mark of a center that the walk meets: a dot for a left center, a square for a right
one. -/
def smallCenter (n : Label) : Elem Num :=
  let left := weight n == 0
  marker (proj n).toReal (if left then .circle else .rect) (11 / 2)
    (ink (if left then leftRole else rightRole))

/-- All the values that the counter number `j` takes on the six walks. -/
def counterRange (j : Nat) : List Int :=
  ((List.range 6).flatMap fun k => (nearWalk k).map (·.getD j 0)).eraseDups

/-- The name of the number `v` of the counter `j`. -/
def numberName (j : Nat) (v : Int) : String :=
  s!"value{j}" ++ (if v < 0 then "m" else "p") ++ toString v.natAbs

/-- The numbers of the counters, and the numbers of steps, each an object that comes and goes. -/
def numberStage : List (Elem Num) :=
  (List.range 5).flatMap (fun j => (counterRange j).map fun v =>
    tag (nearCounter j) s!"${v}$" .base |>.textSize 17 |>.named (numberName j v)) ++
  (List.range 33).map fun n =>
    tag (spot (33 / 20) (31 / 20)) (if n == 1 then "$1$ step" else s!"${n}$ steps") .baseWest
      |>.named s!"steps{n}"

/-- The walk number `k` as one line, and its marks. -/
def walkStage (k : Nat) : List (Elem Num) :=
  let w := nearWalk k
  [ polyline (w.map fun n => .pt (proj n).toReal) |>.width (8 / 5) |>.join .round
      |>.named s!"path{k}",
    scope (w.tail.map smallCenter) |>.named s!"marks{k}" ]

/-- The distances of the six places from the start, to three places. -/
def distanceWords : List String := ["2.236", "1.382", "0.854", "0.528", "0.326", "0.202"]

/-- The end of the walk number `k`: a ring around its place, and the distance under it. -/
def endStage (k : Nat) : List (Elem Num) :=
  let p := nearPlace k
  [ node s!"ring{k}" "" |>.pos (.pt p) |>.shape .circle |>.innerSep 0 |>.minSize 16 16
      |>.stroke (ink focusRole) |>.width (5 / 2),
    tag (spot (33 / 20) (127 / 100)) s!"distance ${distanceWords.getD k ""}$" .baseWest
      (ink focusRole) |>.named s!"distance{k}" ]

/-! ### The places side by side -/

/-- The place of the start while the places are shown side by side. It leaves room for the names. -/
def sideStart : Pt := spot (-17 / 20) (-7 / 10)

/-- The golden ratio as a number of the film. -/
def golden : Num := ofSqrt5 phi

/-- How often the picture is enlarged by `φ`. -/
def enlargements : Nat := 8

/-- The distance from the start to the place in the row `i`: that of the label number `i`, and at
each enlargement by `φ` a label goes to the row before its own. The label that leaves is in the row
`-1`, which is given as `none`. -/
def rowDistance : Option Nat → Num
  | some i => (nearPlace i).1
  | none => golden * (nearPlace 0).1

/-- The top of the stem in the row `i`, seen from the start. -/
def stemTop (i : Option Nat) : Pt :=
  (rowDistance i, num (match i with
    | some i => 2 / 5 + i * 37 / 100
    | none => 3 / 100))

/-- The number of rows with a dot. -/
def dotRows : Nat := 9

/-- The number of rows with a stem and a name. -/
def nameRows : Nat := 6

/-- A label as a formula. -/
def nearText (n : Label) : String := "$(" ++ ",".intercalate (n.toList.map toString) ++ ")$"

/-- The row in which the label number `k` stands before the first enlargement: its own, or the first
one that is not shown. -/
def firstRow (rows k : Nat) : Nat := min k rows

/-- The radius of the small circle about the start. -/
def smallRadius : Rat := 33 / 125

/-- The dots of the places, those nearer to the start under the others. The first six are at their
place in the picture of the walks. A place without a name has a small dot, `next`, and a place with
a name has the dot `place`, which takes over when the name comes. -/
def dotStage : List (Elem Num) :=
  (List.range (dotRows + enlargements)).reverse.flatMap fun k =>
    let p : Pt := (rowDistance (some (firstRow dotRows k)), num 0)
    if k < nameRows then [marker p .circle 7 (ink leftRole) |>.named s!"place{k}"] else
      let row := vadd sideStart (rowDistance (some nameRows), num 0)
      [ marker (vadd sideStart p) .circle (7 / 2) (ink leftRole) |>.width (1 / 2)
          |>.named s!"next{k}" ] ++
      if k < nameRows + enlargements then
        [marker row .circle 7 (ink leftRole) |>.named s!"place{k}"] else []

/-- The line of the places, the stems, which stay, and the names, which go from stem to stem. -/
def sideStage : List (Elem Num) :=
  [ segment (.pt (vadd sideStart (spot (-1 / 4) 0))) (.pt (vadd sideStart (spot 5 0)))
      |>.faint |>.width 1 |>.named "line",
    segment (.pt (vadd sideStart (spot 0 (-1 / 10)))) (.pt (vadd sideStart (spot 0 (1 / 10))))
      |>.width (3 / 2) |>.named "tick",
    tag (vadd sideStart (spot 0 (-3 / 10))) "start" .north |>.named "tickWord" ] ++
  (List.range nameRows).map (fun i =>
    segment (.pt (vadd sideStart (rowDistance (some i), num 0)))
      (.pt (vadd sideStart (stemTop (some i)))) |>.faint |>.width 1 |>.named s!"stem{i}")

/-- The names of the places. -/
def nameStage : List (Elem Num) :=
  (List.range (nameRows + enlargements)).map fun k =>
    tag (vadd (vadd sideStart (stemTop (some (firstRow nameRows k)))) (spot (1 / 25) 0))
      (nearText (labelAt k)) .west |>.named s!"name{k}"

/-- The numbers of enlargements after which the circles about the start have the radius
`smallRadius` in the picture. -/
def circleTimes : List Nat := [0, 5, 8]

/-- The radius in the picture of the circle number `c` after `u` enlargements by `φ`. -/
def circleRadius (c u : Nat) : Num :=
  let e := circleTimes.getD c 0
  (List.replicate (u - e) golden ++ List.replicate (e - u) (golden - num 1)).foldl (· * ·)
    (num smallRadius)

/-- The circle number `c` about the start after `u` enlargements by `φ`. -/
def circleAt (c u : Nat) : Elem Num :=
  disk (.pt sideStart) (circleRadius c u) |>.stroke (ink windowRole) |>.width 2

/-- The circles about the start: the first one, and the two that are smaller when they come, each
as large as it is then. -/
def circleStage : List (Elem Num) :=
  [(0, 0), (1, 0), (2, 5)].map fun (c, u) => circleAt c u |>.named s!"circle{c}"

/-- The row before the row `i`. -/
def rowBefore : Nat → Option Nat
  | 0 => none
  | i + 1 => some i

/-- The enlargement number `u + 1`, by `φ` about the start: every dot and every name goes one row
to the right. The first row leaves, and one comes in at the last. A small dot that reaches the rows
with names gives way to a full one. A circle about the start that has its full size leaves,
and the next one grows. -/
def enlarge (u : Nat) (d : Rat := 6 / 5) : Clip Num :=
  allIn d <|
    ((List.range (nameRows + 1)).flatMap fun i => toNextRow s!"place{u + i}" i nameRows) ++
    ((List.range' nameRows (dotRows + 1 - nameRows)).flatMap fun i =>
      let n := s!"next{u + i}"
      if dotRows + enlargements ≤ u + i then [] else
        (if i = nameRows then [fadeOut n] else []) ++ toNextRow n i dotRows) ++
    (List.range circleTimes.length).flatMap (fun c =>
      let n := s!"circle{c}"
      let grows := morph n (circleAt c (u + 1))
      if circleTimes.getD c 0 = u then [fadeOut n, grows]
      else if circleTimes.getD c 0 > u && (c = 1 || u ≥ 5) then [grows] else []) ++
    (List.range (nameRows + 1)).flatMap fun i =>
      let n := s!"name{u + i}"
      comesOrGoes n i nameRows ++ [slide n (vsub (stemTop (rowBefore i)) (stemTop (some i)))]
where
  /-- What is in the row `0` leaves, and what is in the row after the last one comes. -/
  comesOrGoes (n : String) (i rows : Nat) : List (Clip Num) :=
    if i = 0 then [fadeOut n] else if i = rows then [fadeIn n] else []
  /-- The dot `n` goes from the row `i` to the row before it, among `rows` rows. -/
  toNextRow (n : String) (i rows : Nat) : List (Clip Num) :=
    comesOrGoes n i rows ++
      [slide n (rowDistance (rowBefore i) - rowDistance (some i), num 0)]

/-! ### The film -/

/-- The numbers of the counters and of the steps at the label `n` after `t` steps. -/
def numbersAt (n : Label) (t : Nat) : List String :=
  s!"steps{t}" :: (List.range 5).map fun j => numberName j (n.getD j 0)

/-- The step number `t + 1` of the walk number `k`, in the time `d`: the walker goes to the next
center, and there the numbers change. -/
def walkStep (k t : Nat) (d : Rat) : Clip Num :=
  let w := nearWalk k
  let n := w.getD t zeroLabel
  let m := w.getD (t + 1) zeroLabel
  let old := numbersAt n t
  let new := numbersAt m (t + 1)
  seq ([slide "walker" (vsub (proj m).toReal (proj n).toReal) |>.during d |>.rate .linear] ++
    (old.filter (!new.contains ·)).map vanish ++ (new.filter (!old.contains ·)).map appear)

/-- The walk number `k`: it is drawn from the start while the counters run, and its end gets a
ring. The walk before it leaves, and its end stays as a dot. -/
def walkClip (k : Nat) : Clip Num :=
  let steps := (nearWalk k).length - 1
  let d := walkTime k / steps
  seq ((if k = 0 then [] else
      let last := nearWalk (k - 1)
      (numbersAt (last.getLastD zeroLabel) (last.length - 1)).map vanish ++
      [ allIn (1 / 2) ([s!"path{k - 1}", s!"marks{k - 1}", s!"ring{k - 1}",
          s!"distance{k - 1}"].map fadeOut),
        slide "walker" (vneg (nearPlace (k - 1))) |>.during 0 ]) ++
    (numbersAt zeroLabel 0).map appear ++
    [ fadeIn "walker" |>.during (3 / 10),
      together [ create s!"path{k}" |>.during (walkTime k) |>.rate .linear,
        seq ((List.range steps).map fun t => walkStep k t d) ],
      allIn (2 / 5) (fadeOut "walker" ::
        [s!"marks{k}", s!"place{k}", s!"ring{k}", s!"distance{k}"].map fadeIn) ])

/-- The frame of the film. -/
def nearFrame : Scene.Frame := { center := (97 / 100, 2 / 5), height := 31 / 10, aspect := 43 / 31 }

/-- **Near is not enough.** -/
def nearIsNotEnough : Scene Num := withPoster (name := "row")
  { title := "Near is not enough"
    description := "Six walks of unit steps from one start, drawn one after the other, with 4, 4, \
      8, 12, 20 and 32 steps. Five counters grow, up to 10 and -8, while the ends of the walks \
      come nearer and nearer to the start along one line. At the end the six places stand side by \
      side with their counts, and enlarging the picture about eleven times shows the next ones \
      in the same arrangement."
    width := filmWidth
    frame := nearFrame
    stage :=
      [ segment (.pt (spot (-11 / 10) 0)) (.pt (spot 3 0)) |>.faint |>.width 1 |>.named "axis" ] ++
      (List.range 6).flatMap walkStage ++ sideStage ++ dotStage ++
      (List.range 6).flatMap endStage ++
      nameStage ++ circleStage ++ numberStage ++
      [ leftCenter middle |>.named "start",
        tag (spot 0 (-3 / 25)) "start" .north (ink leftRole) |>.halo |>.named "startWord",
        point middle |>.named "walker" ] ++
      (List.range 5).map fun j =>
        tag (vadd (nearCounter j) (spot 0 (1 / 4))) s!"$n_{j}$" .base (ink quietRole)
          |>.named s!"head{j}"
    play :=
      [ beat "four" "Four steps from the start. The five counts say where we are: 2.236 away."
          [ allIn showTime (["axis", "start", "startWord"].map fadeIn ++
              (List.range 5).map (fun j => fadeIn s!"head{j}")),
            walkClip 0 ],
        beat "nearer" "Other counts, a nearer place: 0.618 times as far as before."
          [ fadeOut "startWord" |>.during (3 / 10), walkClip 1 ],
        beat "eight" "Eight steps, larger counts, and again 0.618 times as far." [walkClip 2],
        beat "twelve" "Twelve steps. The counts grow, and the place comes nearer." [walkClip 3],
        beat "twenty" "Twenty steps, to a place at distance 0.326." [walkClip 4],
        beat "many" "Thirty-two steps. One counter is at 10, and the place is only 0.202 from the \
            start."
          [walkClip 5],
        beat "row" "The six places side by side. From right to left the counts grow."
          ((numbersAt (labelAt 5) 32).map vanish ++
          [ allIn showTime ((["path5", "marks5", "ring5", "distance5"] ++
              (List.range 5).map fun j => s!"head{j}").map fadeOut),
            together (["axis", "start"].map (slide · sideStart) ++
              (List.range 6).map fun k => slide s!"place{k}" sideStart),
            allIn showTime ([fadeOut "axis", fadeOut "start"] ++
              ["line", "tick", "tickWord"].map fadeIn),
            allIn showTime ((List.range 6).flatMap fun k =>
              [fadeIn s!"stem{k}", fadeIn s!"name{k}"]) ]),
        beat "circle" "This small circle about the start holds one of the six already. The \
            dots still nearer are the places that come next."
          [ allIn showTime ("circle0" :: (List.range' 6 3).map (s!"next{·}") |>.map fadeIn) ],
        beat "closer" "Now a circle about eleven times smaller, enlarged with the picture until \
            it is as large. The picture is the same, with larger counts."
          (fadeIn "circle1" :: (List.range 5).map enlarge),
        beat "end" "So a small circle has room for counts as large as you like. Nearness alone \
            does not stop them."
          (fadeIn "circle2" :: (List.range' 5 3).map enlarge) ] }

end TDCSGFigures.Films.Centers

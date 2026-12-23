/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Chord.Parts

/-!
# The film "Cut, slide, repeat"

Three words carry the three pieces of the chord, each onto the chord again. Then the picture turns
until the chord is level and grows by `zoomBy`, the disks go, and the exchange is shown without the
turns: above the pieces in their old order, below in the new one. Both rows close to circles, and one
turn of the inner circle brings its pieces beside those of the outer one. The point `0` makes this
turn again and again and leaves a mark each time.

The turns, the slides and the exchange are exact. The places on the circle and the marks are the
exact parameters of `mark` placed on a circle, rounded to `2⁻²⁴`; the rows between the straight
line and the circle, which are arcs that close evenly, are an illustration. The circles are drawn
larger than the chord is long.

## Main definitions

* `cutSlideRepeat`: the film.
-/

namespace TDCSGFigures.Films.Chord

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early

/-! ### The level rows -/

/-- The height of the row of the old order. -/
def upperRow : Rat := 7 / 10

/-- The height of the row of the new order. -/
def lowerRow : Rat := -7 / 10

/-! ### Closing a row to a circle -/

/-- A floating-point number as a rational one with the denominator `2²⁴`. -/
def rounded (x : Float) : Rat := (x * 16777216).round.toInt64.toInt / (16777216 : Rat)

/-- A row that closes to a circle about `0`: the straight row at the height `row`, the circle with
the radius `radius`. -/
structure Closing where
  /-- The height of the straight row. -/
  row : Rat
  /-- The radius of the circle. -/
  radius : Rat

/-- The number `π`. -/
def piFloat : Float := 3.141592653589793

/-- The radius of the arc and the height of its lowest point when the row is closed to the part `b`,
which is positive: an arc of the angle `2πb`. -/
def Closing.arc (c : Closing) (b : Rat) : Float × Float :=
  let b := toFloat b
  let r := toFloat c.radius
  let long := 2 * toFloat zoomBy * toFloat (halfChord.near 40)
  let length := (1 - b) * long + b * 2 * piFloat * r
  (length / (2 * piFloat * b), (1 - b) * toFloat c.row - b * r)

/-- The place of the part `s` of the row, at the distance `h` toward the inner side, when the row is
closed to the part `b`. -/
def Closing.place (c : Closing) (b : Rat) (s : QSqrt5) (h : Rat := 0) : Pt :=
  if b = 0 then rowPoint (s * rat 2 - rat 1) (c.row + h) else
    let (r, low) := c.arc b
    let angle := (toFloat ((ofSqrt5 s).near 40) - 0.5) * 2 * piFloat * toFloat b
    let r' := r - toFloat h
    spot (rounded (r' * angle.sin)) (rounded (low + r - r' * angle.cos))

/-- The parts of the row between consecutive entries of `ss`, as arcs or as straight lines. -/
def Closing.path (c : Closing) (b : Rat) (ss : List QSqrt5) : Elem Num :=
  let p := fun s => c.place b s
  match ss with
  | [] => scope []
  | s :: rest =>
    if b = 0 then draw (rest.foldl (fun q s => q.lineTo (.pt (p s))) (Path.start (.pt (p s))))
    else
      let (r, low) := c.arc b
      let m := spot 0 (rounded (low + r))
      draw (rest.foldl (fun q s => q.arcTo (.pt m) (.pt (p s))) (Path.start (.pt (p s))))

/-- The parts of a row that are closed at the times `0, 1/n, …, 1`. -/
def closingKeys : List Rat := (List.range 9).map fun j : Nat =>
  let x : Rat := (j : Rat) / 8
  x * x * (3 - 2 * x)

/-- The parameter `t` as a part of the row. -/
def partOf (t : QSqrt5) : QSqrt5 := (t + rat 1) * rat (1 / 2)

/-- The keys of an opening or a closing as clips, each with its share of the time `d`. -/
def inKeys (keys : List Rat) (d : Rat) (f : Rat → Rat → List (Clip Num)) : Clip Num :=
  seq ((keys.zip keys.tail).map fun (b, b') =>
    together (f b b') |>.during (d / (keys.length - 1 : Nat)) |>.rate .linear)

/-- An object keeps its place `s` in the row while the row closes. -/
def ride (c : Closing) (n : String) (s : QSqrt5) (h b b' : Rat) : Clip Num :=
  slide n (vsub (c.place b' s h) (c.place b s h))

/-! ### The two circles -/

/-- The row of the old order, which becomes the inner circle. -/
def inner : Closing := { row := upperRow, radius := 6 / 5 }

/-- The row of the new order, which becomes the outer circle. -/
def outer : Closing := { row := lowerRow, radius := 3 / 2 }

/-- A piece with its place in the row `c`, the letter of its objects, and the side of its number. -/
structure Rider where
  /-- The number of the piece. -/
  index : Nat
  /-- The row. -/
  row : Closing
  /-- The first letters of the names of the objects. -/
  pre : String
  /-- The ends of the piece as parameters. -/
  ends : QSqrt5 × QSqrt5
  /-- The distance of the number to the inner side. -/
  gap : Rat

/-- The line of the piece when its row is closed to the part `b`. -/
def Rider.line (p : Rider) (b : Rat) : Elem Num :=
  p.row.path b [partOf p.ends.1, partOf p.ends.2] |>.stroke (ink (pieceRole p.index))
    |>.width thickPiece

/-- The pieces of both rows. -/
def riders : List Rider :=
  [1, 2, 3].flatMap fun i =>
    [ { index := i, row := inner, pre := "in", ends := pieceEnds i, gap := numberGap },
      { index := i, row := outer, pre := "out", ends := imageEnds i, gap := -numberGap } ]

/-- The names of the line and the number of the piece. -/
def Rider.names (p : Rider) : List String :=
  [s!"{p.pre}Line{p.index}", s!"{p.pre}Number{p.index}"]

/-- The objects of the pieces that ride, at their places in the straight rows. -/
def riderStage : List (Elem Num) :=
  riders.flatMap fun p =>
    [ p.line 0 |>.named s!"{p.pre}Line{p.index}",
      pieceNumber p.index (p.row.place 0 (partOf (half p.ends)) p.gap)
        |>.named s!"{p.pre}Number{p.index}" ]

/-- The names of the objects of one circle. -/
def ringNames (pre : String) : List String :=
  (riders.filter (·.pre == pre)).flatMap Rider.names

/-- Both rows close to circles. -/
def closeRows (d : Rat) : Clip Num :=
  inKeys closingKeys d fun b b' => riders.flatMap fun p =>
    [ morph s!"{p.pre}Line{p.index}" (p.line b'),
      ride p.row s!"{p.pre}Number{p.index}" (partOf (half p.ends)) p.gap b b' ]

/-- The turn of the circle that the exchange is, `φ - 1` of a full turn, less than `2⁻²⁴` below it. -/
def exchangeTurn : Rat := (ofSqrt5 (goldenInt (-1) 1)).near 24

/-! ### The marks -/

/-- The row that the circle of the marks opens to. It lies low, so that the ends stay in the picture
while the circle opens. -/
def markRow : Closing := { row := -7 / 10, radius := 3 / 2 }

/-- The number of the jumps in the film. -/
def jumpCount : Nat := 33

/-- The parts of the row where the marks are. -/
def markParts : List QSqrt5 := (List.range (jumpCount + 1)).map mark

/-- A mark as a small disk. -/
def markDot (p : Pt) : Elem Num := region (disk (.pt p) (num (11 / 200))) .ink 1

/-- The circle of the marks, or the row that it opens to. -/
def markLine (b : Rat) : Elem Num :=
  markRow.path b [rat 0, rat (1 / 2), rat 1] |>.faint |>.width (8 / 5)

/-- The time of the jump `k`: the first ones go slowly. -/
def jumpTime (k : Nat) : Rat :=
  if k ≤ 3 then moveTime else if k ≤ 8 then 7 / 10 else 3 / 10

/-- The point makes the jumps from the number `lo` to the number `hi`. -/
def jumps (lo hi : Nat) : Clip Num :=
  seq ((List.range (hi + 1 - lo)).map fun i =>
    let k := lo + i
    seq [ turnAbout "walker" middle exchangeTurn |>.during (jumpTime k),
      countTo k, fadeIn s!"mark{k}" |>.during (1 / 20) ])

/-! ### The film -/

/-- The frame of the film. -/
def cutFrame : Frame := { height := 47 / 10, aspect := 132 / 94 }

/-- What stands on the stage. A later copy lies below the earlier ones, so that the pieces that have
landed stay visible. -/
def cutStage : List (Elem Num) :=
  fans criticalNear ++ twoDisks criticalNear ++
  wholeChord ++ [1, 2, 3].flatMap pieceOnChord ++ cutMarks ++ [3, 2, 1].flatMap pieceCopy ++
  [ segment (.pt (rowPoint (rat (-1)) lowerRow)) (.pt (rowPoint (rat 1) lowerRow)) |>.faint
      |>.width fineLine |>.named "base" ] ++ riderStage ++
  [ tag (spot 0 (upperRow + 13 / 20)) "before" .center (ink quietRole) |>.named "before",
    tag (spot 0 (lowerRow - 13 / 20)) "after" .center (ink quietRole) |>.named "after",
    segment (.pt (spot 0 (21 / 20))) (.pt (spot 0 (33 / 20))) |>.width (8 / 5) |>.named "join",
    markLine 1 |>.named "ring" ] ++
  markParts.zipIdx.map (fun (s, k) => markDot (markRow.place 1 s) |>.named s!"mark{k}") ++
  tallies (-33 / 50, -1 / 5) "jumps:" (7 / 10) jumpCount ++
  [ scope (markParts.map fun s => markDot (markRow.place 1 s)) |>.named "marks",
    jumper (markRow.place 1 (rat (1 / 2))),
    tag (markRow.place 1 (rat (1 / 2)) (3 / 10)) "0" |>.named "zero",
    tag (linePoint (rat 0) (3 / 10)) "0" |>.named "zeroBack" ]

/-- **Cut, slide, repeat.** -/
def cutSlideRepeat : Scene Num := withPoster (name := "turn")
  { title := "Cut, slide, repeat"
    description := "Two overlapping disks with a slanted chord in the lens, cut into three pieces. \
      Turns of the disks carry each piece back onto the chord, in the new order 3, 1, 2. The old and \
      the new order close to two circles, and one turn of the inner circle makes them agree. A \
      point makes this turn again and again and leaves a new mark each time."
    width := filmWidth
    frame := cutFrame
    trackers := [("q", 0), ("share", 0)]
    stage := cutStage
    derived :=
      [ tracking fun v => showing (v "share")
          [decimal "shareText" "q" (spot (-33 / 50) (3 / 20)) 3 "" " of a turn" .ink v] ]
    play :=
      [ beat "fits" "At the critical radius, this chord just fits inside both disks."
          [create "chord" |>.during moveTime, together [fadeIn "endLeft", fadeIn "endRight"]],
        beat "cut" "Cut it into three pieces."
          [ together [create "cut0", create "cut1"] |>.during showTime,
            together ((pieceNames ++ numberNames).map fadeIn ++
              ["chord", "endLeft", "endRight"].map fadeOut) |>.during showTime ],
        beat "word1" "A few turns carry piece 1 back onto the chord, shifted along it."
          [fadeIn "copy1", playWord "copy1" word₁ 1, fadeIn "landed1"],
        beat "word2" "Another list of turns carries piece 2 to the place beside it."
          [fadeIn "copy2", playWord "copy2" word₂ (3 / 5), fadeIn "landed2"],
        beat "word3" "A third one carries piece 3 to the other end."
          [fadeIn "copy3", playWord "copy3" word₃ (3 / 5), fadeIn "landed3"],
        beat "close" "Now leave out the turns, and look only at what they do to the chord."
          [ together ((["copy1", "copy2", "copy3", "landed1", "landed2", "landed3",
              "cut0", "cut1"] ++ numberNames).map fadeOut),
            allIn 2 ((pieceNames ++ diskNames).map approach ++
              pieceNames.map (slide · (spot 0 upperRow)) ++ diskNames.map fadeOut),
            together ((ringNames "in").map fadeIn ++ ["base", "before"].map fadeIn),
            together (pieceNames.map vanish) ],
        beat "exchange" "The three pieces fill the chord again, in a new order."
          (([1, 2, 3].map fun i => exchangePiece i) ++ [fadeIn "after"]),
        beat "bend" "Join the ends of the chord, before and after."
          [ together (["before", "after", "base"].map fadeOut), closeRows 3, fadeIn "join" ],
        beat "turn" "The whole exchange is a single turn of the circle."
          [ allIn showTime [set "share" 1],
            allIn 3 (set "q" exchangeTurn ::
              (ringNames "in").map (turnAbout · middle exchangeTurn)) ],
        beat "jump" "Follow the point 0, the middle of the chord. Each jump is the same turn and \
            leaves a mark."
          [ together ((ringNames "in" ++ ringNames "out").map fadeOut ++ [fadeIn "ring"]),
            together (["mark0", "walker", "zero"].map fadeIn ++ [fadeIn "countWord"]), countTo 0,
            jumps 1 3 ],
        beat "many" "The turn is not a fraction of whole numbers, so no mark is ever hit twice."
          [ jumps 4 jumpCount ],
        beat "open" "Cut the circle open again. Every mark is a place of the point on the chord."
          [ together ([fadeOut "walker", fadeOut "zero", fadeOut "join"] ++
              [fadeOut "countWord", fadeOut s!"count{jumpCount}", set "share" 0 |>.during showTime]),
            together (appear "marks" :: (List.range (jumpCount + 1)).map (vanish s!"mark{·}")),
            inKeys closingKeys.reverse 3 fun _ b' =>
              [ morph "ring" (markLine b'),
                morph "marks" (scope (markParts.map fun s => markDot (markRow.place b' s))) ] ],
        beat "home" "So turns by fifths bring the point 0 to infinitely many places. Here are the \
            first 34."
          [ allIn 2 (["ring", "marks"].map (slide · (spot 0 (-markRow.row))) ++
              ("ring" :: "marks" :: diskNames).map goBack ++ diskNames.map fadeIn),
            fadeIn "zeroBack" ] ] }
where
  /-- The piece `i` goes from the upper row to its place in the lower one. -/
  exchangePiece (i : Nat) : Clip Num :=
    let names := [s!"outLine{i}", s!"outNumber{i}"]
    let v := vsub (rowPoint (half (pieceEnds i)) upperRow) (rowPoint (half (imageEnds i)) lowerRow)
    seq [ together (names.map fadeIn ++ names.map fun n => slide n v |>.during 0),
      allIn moveTime (names.map (slide · (vneg v))) ]

end TDCSGFigures.Films.Chord

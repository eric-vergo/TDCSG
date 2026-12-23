/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Chord.Parts

/-!
# The film "Why it needs this radius"

The disks shrink to the radius `2.05`, where the failures are large enough to be seen; by
`failing_below` and `tests_dichotomy` the same letters fail at every radius from `1.992` up to the
critical one. Each word is played up to its first letter that does not reach the whole piece: letter
1 of word 3, letter 2 of word 2, letter 3 of word 1. The part outside the disk stays behind.

Then, at the radius `2.13`, the level chord is shown with the places whose word misses a letter
(`gaps`), and the point `0` returns six times until it lands in one of them (`returns_below`).

The places where a rim cuts a piece are rounded to about `2⁻²⁰`. The half circles on which the point
goes from place to place are a choice of the drawing.

## Main definitions

* `insidePart`: how far a piece lies in the disk that turns.
* `gaps`: the parts of the chord that a word misses.
* `smallerDisks`: the film.
-/

namespace TDCSGFigures.Films.Chord

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early

/-- The radius at which the pieces tear. -/
def tornRadius : Rat := 41 / 20

/-- The radius of the returns. -/
def returnRadius : Rat := 213 / 100

/-- Where the segment from `p` to `q` cuts the rim of the radius `r` about `c`, as a part of the way
from `p`: the place where it leaves the disk, or, if `p` is outside, where it enters. -/
def rimCut (r : Rat) (c p q : Pt) (leaves : Bool) : Rat :=
  let (px, py) := nearPoint (vsub p c)
  let (dx, dy) := nearPoint (vsub q p)
  let a := dx * dx + dy * dy
  let b := dx * px + dy * py
  let root := sqrtNear (b * b - a * (px * px + py * py - r * r))
  if leaves then (root - b) / a else (-b - root) / a

/-- The part of the piece `i` that lies in the disk of the letter `k` at the radius `r`, from one
fraction of its length to another. -/
def insidePart (r : Rat) (i k : Nat) : Rat × Rat :=
  let (p, q) := (wordPath i).getD k (origin, origin)
  let c := centerOf (isLeft ((wordPiece i).1.getD k .a))
  let failing := (failingTests (rat (r * r)) i).filter (·.1 == k) |>.map (·.2)
  ( if failing.contains false then rimCut r c (pt p) (pt q) false else 0,
    if failing.contains true then rimCut r c (pt p) (pt q) true else 1 )

/-- The number of the first letter of the word `i` that misses a part of its piece. -/
def firstMiss (i : Nat) : Nat := ((tightTests.getD (i - 1) []).head?.map (·.1)).getD 0

/-! ### The torn pieces -/

/-- The point at the fraction `s` of the piece `i` after `k` letters. -/
def onPiece (i k : Nat) (s : Rat) : Pt :=
  let (p, q) := (wordPath i).getD k (origin, origin)
  vadd (pt p) (vsmul (num s) (vsub (pt q) (pt p)))

/-- The part that the disk takes (`taken<i>`), and the one that stays (`stays<i>`) with its words. -/
def tornStage (i : Nat) : List (Elem Num) :=
  let k := firstMiss i
  let (lo, hi) := insidePart tornRadius i k
  let (lo', hi') := if lo = 0 then (hi, 1) else (0, lo)
  let e := onPiece i k ((lo' + hi') / 2)
  let side : Rat := if klt e.1 (num 0) then -1 else 1
  [ pieceLine i (onPiece i k lo) (onPiece i k hi) thickPiece |>.named s!"taken{i}",
    pieceLine i (onPiece i k lo') (onPiece i k hi') thickPiece |>.named s!"stays{i}",
    tag (vadd e (spot (side / 5) (1 / 5))) "stays behind" (if side < 0 then .east else .west)
      |>.named s!"behind{i}" ]

/-- The word `i` is played up to the letter that misses a part of its piece. -/
def tear (i : Nat) : List (Clip Num) :=
  let w := (wordPiece i).1
  let k := firstMiss i
  let before := if k = 0 then none else w[k - 1]?
  let l := w.getD k .a
  [ fadeIn s!"copy{i}" ] ++
  ((none :: w.map some).zip (w.take k)).flatMap (fun (b, l) =>
    [changeFan b (some l), playLetter [s!"copy{i}"] l 1]) ++
  [ changeFan before (some l),
    together [vanish s!"copy{i}", appear s!"taken{i}", appear s!"stays{i}"],
    together [playLetter [s!"taken{i}"] l moveTime, fadeIn s!"behind{i}"],
    fadeOut (fanName (isLeft l)) ]

/-- The torn piece `i` goes. -/
def mend (i : Nat) : Clip Num :=
  together ([s!"taken{i}", s!"stays{i}", s!"behind{i}"].map fadeOut)

/-! ### The gaps and the returns -/

/-- The parts of the chord that a word misses at the radius `r`: for each word and each end of its
piece the largest part that one of the letters does not reach, as parameters. -/
def gaps (r : Rat) : List (Num × Num) :=
  [1, 2, 3].flatMap fun i =>
    let (a, b) := pieceEnds i
    let at' := fun (s : Rat) => ofSqrt5 a + num s * ofSqrt5 (b - a)
    let parts := (List.range (wordPiece i).1.length).map (insidePart r i)
    let lo := parts.foldl (fun x p => max x p.1) 0
    let hi := parts.foldl (fun x p => min x p.2) 1
    (if 0 < lo then [(at' 0, at' lo)] else []) ++ if hi < 1 then [(at' hi, at' 1)] else []

/-- The height of the level chord. -/
def levelHeight : Rat := -7 / 10

/-- The point of the level chord with the parameter `t`. -/
def levelPoint (t : Num) (h : Rat := 0) : Pt :=
  (num zoomBy * halfChord * t, num (levelHeight + h))

/-- A gap as a band across the level chord. -/
def gapBand (g : Num × Num) : Elem Num :=
  let h : Rat := 11 / 50
  let corners := [levelPoint g.1 (-h), levelPoint g.2 (-h), levelPoint g.2 h, levelPoint g.1 h]
  polygon (corners.map .pt) |>.paint (.flat (ink infiniteRole) true) |>.fillOpacity (3 / 10)
    |>.stroke (ink infiniteRole) |>.width 1

/-- The number of returns of the point `0` before a letter misses it, at `returnRadius`. -/
def returnCount : Nat := 6

/-- The point goes from the return `k` to the next one, on the upper half of a circle. -/
def hop (k : Nat) : Clip Num :=
  let t := returnAt k
  let t' := returnAt (k + 1)
  seq [ turnAbout "walker" (levelPoint (ofSqrt5 (half (t, t'))))
      (if QSqrt.lt t t' then -1 / 2 else 1 / 2) |>.during moveTime,
    countTo (k + 1) ]

/-! ### The film -/

/-- The words for the radius: exact at the two radii of the film, else three decimals. -/
def radiusWord (v : String → Rat) : Elem Num :=
  let r := v "r"
  let p := spot (-16 / 5) (-21 / 10)
  if r = tornRadius || r = returnRadius then decimal "radius" "r" p 2 "$r = " "$" .ink v
  else decimal "radius" "r" p 3 "$r \\approx " "$" .ink v

/-- The disks go from the radius `r` to the radius `r'`. -/
def resize (r r' : Rat) : List (Clip Num) :=
  [ scaleAbout "left" (centerOf true) (r' / r), scaleAbout "right" (centerOf false) (r' / r),
    set "r" r' ]

/-- The frame of the film. -/
def smallerFrame : Frame := { height := 47 / 10, aspect := 132 / 94 }

/-- The gap in which the point `0` stops, at the left end of the piece 2. -/
def stopGap : Num × Num := (gaps returnRadius).getD 1 (num 0, num 0)

/-- The inset with the place where the point `0` stops. There a marker takes the place of the point
(`stopped`), because the inset enlarges disks of the plane and not markers. -/
def stopInset : Inset :=
  closeUp smallerFrame "glass" (nearPoint (levelPoint (num (1 / 2) * (stopGap.1 + stopGap.2)))) (1 / 10)
    (1 / 50, 18 / 25) (17 / 50, 49 / 50)

/-- **Why it needs this radius.** -/
def smallerDisks : Scene Num := withPoster (name := "word3")
  { title := "Why it needs this radius"
    description := "The two disks shrink a little, and the ends of the chord stick out. Each of the \
      three words now has a turn that misses a small part of its piece, and that part stays behind. \
      At the radius 2.13 the missed parts are shaded on the chord, and the point 0 lands in one of \
      them after six returns."
    width := filmWidth
    frame := smallerFrame
    trackers := [("r", criticalNear)]
    stage := fans tornRadius ++ twoDisks criticalNear ++ wholeChord ++
      [1, 2, 3].flatMap pieceOnChord ++ cutMarks ++ [1, 2, 3].flatMap (fun i => (pieceCopy i).take 1) ++
      [3, 2, 1].flatMap tornStage ++
      [ scope ((gaps returnRadius).map gapBand) |>.named "gaps" ] ++
      [1, 2, 3].map (fun i =>
        pieceNumber i (levelPoint (ofSqrt5 (half (pieceEnds i))) (-21 / 50)) |>.named s!"level{i}") ++
      tallies (9 / 5, -43 / 20) "returns:" (17 / 20) returnCount ++
      [ tag (levelPoint (num 0) (-21 / 50)) "0" |>.named "zero",
        jumper (levelPoint (num 0)),
        point (levelPoint (ofSqrt5 (returnAt returnCount))) |>.named "stopped",
        tag (spot (-19 / 20) (9 / 5)) s!"enlarged ${(enlargement smallerFrame stopInset + 1 / 2).floor}\\times$"
          .west (ink quietRole) |>.named "glassWord" ]
    trails := [{ keepTrail "walker" with style := { stroke := some (ink focusRole), width := some 2 } }]
    insets := [stopInset]
    derived :=
      [ radiusWord ]
    play :=
      [ beat "fits" "At the critical radius the ends of the chord lie exactly on the rims."
          [wait (1 / 2)],
        beat "shrink" "Make the disks smaller, and both ends stick out."
          [together (resize criticalNear tornRadius) |>.during 2],
        beat "word3" "Word 3 begins with the left disk. The end outside the disk stays behind: the \
            piece is torn."
          ([ together ((pieceNames ++ numberNames ++ ["cut0", "cut1"]).map fadeIn ++
              ["chord", "endLeft", "endRight"].map fadeOut) ] ++ tear 3),
        beat "word2" "Word 2 fails at its second turn: the right disk leaves one end of the \
            piece behind." (mend 3 :: tear 2),
        beat "word1" "Word 1 fails at its third turn: the right disk leaves one end of the \
            piece behind." (mend 2 :: tear 1),
        beat "gaps" "Nearer to the critical radius the lost parts are smaller, but they are there. \
            Here they are shaded."
          [ mend 1, together (resize tornRadius returnRadius) |>.during moveTime,
            together ((["cut0", "cut1"] ++ numberNames).map fadeOut),
            allIn 2 ((pieceNames ++ diskNames).map approach ++
              pieceNames.map (slide · (spot 0 levelHeight)) ++ diskNames.map fadeOut),
            together ("gaps" :: ["level1", "level2", "level3"] |>.map fadeIn) ],
        beat "follow" "Follow the point 0. Each arc is one whole word, which returns the point \
            to the chord."
          ([ together [fadeIn "walker", fadeIn "zero", fadeIn "countWord"], countTo 0 ] ++
            (List.range 3).map hop),
        beat "miss" "After six returns it lands in a lost part, and the next word misses it."
          (((List.range (returnCount - 3)).map fun k => hop (k + 3)) ++
            [ together [vanish "walker", appear "stopped"],
              together [fadeIn "glass", fadeIn "glassWord"] ]) ] }

end TDCSGFigures.Films.Chord

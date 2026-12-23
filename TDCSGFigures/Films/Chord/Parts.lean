/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Chord
import TDCSGFigures.Films.Style

/-!
# The parts of the films about the chord

The two disks at the critical radius, the chord with its three pieces, and the words as chains of
turns. A piece on the chord is a thin line with its number below it. Its copy, which the words carry,
is a thick line, with its number above it when it has landed, so that the chord can show both.

The ends of the pieces and all turns are exact. The critical radius `R = √(3 + φ)` is not in the
field of the films and is replaced by a rational number less than `2⁻²⁰` below it (`criticalNear`).

## Main definitions

* `twoDisks`, `fans`: the disks, and the turning disk with its five spokes.
* `linePoint`: a point of the line of the chord with a distance from it.
* `pieceOnChord`, `pieceCopy`, `cutMarks`: the pieces and the cuts.
* `tallies`, `countTo`: a count that goes on.
* `approach`, `rowPoint`: the chord made level and enlarged.
* `playWord`: a word as a clip.
-/

namespace TDCSGFigures.Films.Chord

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early

/-- A rational number less than `2⁻²⁰` below the critical radius. -/
def criticalNear : Rat := sqrtNear ((ofSqrt5 threePlusPhi).near 40)

/-- A point of `ℤ[ζ₅]` in the plane of a film. -/
def pt (z : Zeta5) : Pt := z.toReal

/-- Half the length of the chord, `|E| = 2 cos 54°`. -/
def halfChord : Num := num 2 * .cos 3

/-- The unit vector along the chord, `18°` above the horizontal. -/
def alongChord : Pt := unitVectors.getD 1 (0, 0)

/-- The unit vector that points up from the chord. -/
def acrossChord : Pt := unitVectors.getD 6 (0, 0)

/-- The point `t E`, moved across the chord by `h`. -/
def linePoint (t : QSqrt5) (h : Rat := 0) : Pt :=
  vadd (vsmul (ofSqrt5 t * halfChord) alongChord) (vsmul (num h) acrossChord)

/-- The ends of the piece `i` as parameters. -/
def pieceEnds (i : Nat) : QSqrt5 × QSqrt5 :=
  let (p, q) := pieces.getD (i - 1) ((0, 0), (0, 0))
  (goldenInt p.1 p.2, goldenInt q.1 q.2)

/-- The ends of the image of the piece `i` as parameters. -/
def imageEnds (i : Nat) : QSqrt5 × QSqrt5 :=
  let (p, q) := images.getD (i - 1) ((0, 0), (0, 0))
  (goldenInt p.1 p.2, goldenInt q.1 q.2)

/-- The middle of two parameters. -/
def half (e : QSqrt5 × QSqrt5) : QSqrt5 := (e.1 + e.2) * rat (1 / 2)

/-! ### The disks -/

/-- The center of the left or the right disk. -/
def centerOf (left : Bool) : Pt := spot (if left then -1 else 1) 0

/-- The two circles of the radius `r` with their centers. -/
def twoDisks (r : Rat) : List (Elem Num) :=
  [ disk (.pt (centerOf true)) (num r) |>.stroke (ink leftRole) |>.width (8 / 5) |>.named "left",
    disk (.pt (centerOf false)) (num r) |>.stroke (ink rightRole) |>.width (8 / 5)
      |>.named "right",
    leftCenter (centerOf true) |>.named "leftCenter",
    rightCenter (centerOf false) |>.named "rightCenter" ]

/-- The name of the fan of a disk. -/
def fanName (left : Bool) : String := if left then "leftFan" else "rightFan"

/-- A disk of the radius `r` as it is shown while it turns: with a tint and five spokes. A turn by a
fifth takes the spokes to each other. -/
def fan (left : Bool) (r : Rat) : Elem Num :=
  let c := centerOf left
  let i := ink (if left then leftRole else rightRole)
  scope (region (disk (.pt c) (num r)) i (1 / 8) ::
    (List.range 5).map fun j =>
      segment (.pt c) (.pt (vadd c (vsmul (num (if left then r else -r)) (arrow5 j))))
        |>.stroke i |>.width fineLine |>.opacity (1 / 2)) |>.named (fanName left)

/-- The fans of both disks. -/
def fans (r : Rat) : List (Elem Num) := [fan true r, fan false r]

/-! ### The pieces -/

/-- The distance of the number of a piece from its line. -/
def numberGap : Rat := 11 / 50

/-- A piece between two points as a line of the width `w` in its color. -/
def pieceLine (i : Nat) (p q : Pt) (w : Rat) : Elem Num :=
  segment (.pt p) (.pt q) |>.stroke (ink (pieceRole i)) |>.width w

/-- The number of a piece at a point. -/
def pieceNumber (i : Nat) (p : Pt) : Elem Num := tag p s!"{i}" .center (ink (pieceRole i))

/-- The width of a piece on the chord, and of the copy that is carried. -/
def thinPiece : Rat := 2

/-- The width of the copy of a piece that a word carries. -/
def thickPiece : Rat := 5

/-- The piece `i` in its place on the chord: the line `piece<i>` and the number `number<i>`. -/
def pieceOnChord (i : Nat) : List (Elem Num) :=
  let e := pieceEnds i
  [ pieceLine i (linePoint e.1) (linePoint e.2) thinPiece |>.named s!"piece{i}",
    pieceNumber i (linePoint (half e) (-numberGap)) |>.named s!"number{i}" ]

/-- The names of the lines of the pieces. -/
def pieceNames : List String := ["piece1", "piece2", "piece3"]

/-- The names of the numbers of the pieces. -/
def numberNames : List String := ["number1", "number2", "number3"]

/-- The names of the disks with their centers. -/
def diskNames : List String := ["left", "right", "leftCenter", "rightCenter"]

/-- The copy of the piece `i`, at first on the piece: the line `copy<i>`, and the number `landed<i>`
where the copy lands. -/
def pieceCopy (i : Nat) : List (Elem Num) :=
  let e := pieceEnds i
  [ pieceLine i (linePoint e.1) (linePoint e.2) thickPiece |>.named s!"copy{i}",
    pieceNumber i (linePoint (half (imageEnds i)) numberGap) |>.named s!"landed{i}" ]

/-- The parameters of the two cuts. -/
def cuts : List QSqrt5 := [(pieceEnds 1).2, (pieceEnds 2).2]

/-- The two cuts as short lines across the chord: the objects `cut0` and `cut1`. -/
def cutMarks : List (Elem Num) :=
  cuts.zipIdx.map fun (t, i) =>
    segment (.pt (linePoint t (-1 / 9))) (.pt (linePoint t (1 / 9))) |>.width (8 / 5)
      |>.named s!"cut{i}"

/-- An end of a piece that lies on a rim. -/
def rimDot (p : Pt) : Elem Num := marker p .circle 7 .ink

/-- The chord as one line, and its ends on the rims. -/
def wholeChord : List (Elem Num) :=
  [ segment (.pt (linePoint (rat (-1)))) (.pt (linePoint (rat 1))) |>.width thinPiece
      |>.named "chord",
    rimDot (pt chordEnd) |>.named "endRight", rimDot (pt (-chordEnd)) |>.named "endLeft" ]

/-! ### The walker -/

/-- A point of the size `d` points as a disk of the plane, in a film `132 / 20` units wide. -/
def smallDisk (p : Pt) (d : Rat) (i : Ink) (o : Rat) : Elem Num :=
  region (disk (.pt p) (num (d / 2 * (132 / 20) / filmWidth))) i o

/-- The point that jumps, in the look of `point`: made of disks of the plane and not of markers,
because the writer needs many times longer for a marker that makes many turns. -/
def jumper (p : Pt) : Elem Num :=
  scope [ smallDisk p 17 (ink focusRole) (3 / 10), smallDisk p 11 .page 1, smallDisk p 9 .ink 1 ]
    |>.named "walker"

/-! ### Counting -/

/-- The word `pre` at `p` and the numbers from `0` to `n` after it at the distance `gap`: the objects
`countWord` and `count0`, `count1`, …, of which each takes the place of the one before it. A number
that follows a tracked value takes the writer many times longer. -/
def tallies (p : Rat × Rat) (pre : String) (gap : Rat) (n : Nat) : List (Elem Num) :=
  (tag (spot p.1 p.2) pre .baseWest |>.named "countWord") ::
    (List.range (n + 1)).map fun k =>
      tag (spot (p.1 + gap) p.2) s!"{k}" .baseWest |>.named s!"count{k}"

/-- The number `k` takes the place of the one before it. -/
def countTo (k : Nat) : Clip Num :=
  together (appear s!"count{k}" :: if k = 0 then [] else [vanish s!"count{k - 1}"])

/-! ### The level chord -/

/-- How much the picture grows when the chord turns level. -/
def zoomBy : Rat := 23 / 10

/-- The object is turned and enlarged with the whole picture, about `0`. -/
def approach (n : String) : Clip Num :=
  together [scaleAbout n middle zoomBy, turnAbout n middle (-1 / 20)]

/-- The way back from `approach`. -/
def goBack (n : String) : Clip Num :=
  together [scaleAbout n middle (1 / zoomBy), turnAbout n middle (1 / 20)]

/-- The place of the parameter `t` on the level chord at the height `y`. -/
def rowPoint (t : QSqrt5) (y : Rat) : Pt := (num zoomBy * halfChord * ofSqrt5 t, num y)

/-! ### The words -/

/-- Whether a letter turns the left disk. -/
def isLeft (l : Letter) : Bool := l.centre == leftCentre

/-- The turn of a letter: a fifth, clockwise for `a` and `b`. -/
def letterTurn : Letter → Turn
  | .a | .b => -1 / 5
  | .aInv | .bInv => 1 / 5

/-- A letter for the pictures. -/
def letterTex : Letter → String
  | .a => "$a$" | .b => "$b$" | .aInv => "$a^{-1}$" | .bInv => "$b^{-1}$"

/-- The object `n` and the fan of the disk make the turn of the letter `l` in the time `d`. -/
def playLetter (names : List String) (l : Letter) (d : Rat) : Clip Num :=
  allIn d ((fanName (isLeft l) :: names).map fun n =>
    turnAbout n (centerOf (isLeft l)) (letterTurn l))

/-- The fans change from the disk that turned to the one that turns next, if it is another one. -/
def changeFan (before next : Option Letter) : Clip Num :=
  let b := before.map isLeft
  let n := next.map isLeft
  if b == n then wait 0 else
    together ((b.map fun s => fadeOut (fanName s)).toList ++
      (n.map fun s => fadeIn (fanName s)).toList) |>.during (3 / 10)

/-- The object `n` is carried by the letters of the word, each in the time `d`. -/
def playWord (n : String) (w : List Letter) (d : Rat) : Clip Num :=
  seq (((none :: w.map some).zip w).flatMap (fun (b, l) =>
    [changeFan b (some l), playLetter [n] l d]) ++ [changeFan w.getLast? none])

end TDCSGFigures.Films.Chord

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Chord.Parts

/-!
# The films of the three words, letter by letter

For the reader who wants to see every turn: one film for each word, with a step for each letter. The
word stands below the disks with a bar under the letter that is played. Before a letter whose disk
only just reaches the piece, a point marks the end of the piece that lies on the rim (`tightTests`).
All turns are exact.

## Main definitions

* `oneWord`: the film of the word `i`.
-/

namespace TDCSGFigures.Films.Chord

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early

/-- The size of the letters of the word. They are larger than other words in the picture, so that the
exponents can be read on a phone. -/
def letterSize : Rat := 20

/-- The place of the letter `k` of a word of `n` letters. -/
def letterSpot (n k : Nat) (y : Rat := -129 / 50) : Pt :=
  spot (((k : Rat) - ((n : Rat) - 1) / 2) * 19 / 20) y

/-- The end of the piece `i` that lies on the rim before the letter `k`, if there is one. -/
def rimEnd? (i k : Nat) : Option Pt := do
  let (_, atEnd) ← (tightTests.getD (i - 1) []).find? (·.1 == k)
  let (p, q) ← (wordPath i)[k]?
  return pt (if atEnd then q else p)

/-- The name of a disk in a caption. -/
def diskWord (l : Letter) : String := if isLeft l then "left" else "right"

/-- What a letter does, for the caption. -/
def letterWord (l : Letter) : String :=
  s!"The {diskWord l} disk turns {if letterTurn l < 0 then "" else "back "}by a fifth."

/-- The caption of the letter `k` of the word `i`, with a remark on the next letter. -/
def letterCaption (i k : Nat) (l : Letter) : String :=
  let next := (wordPiece i).1[k + 1]?
  letterWord l ++ match rimEnd? i (k + 1), next with
    | some _, some l' => s!" One end now lies exactly on the rim of the {diskWord l'} disk, \
        which turns next."
    | _, _ => ""

/-- The first caption, for each word. -/
def firstCaption : Nat → String
  | 1 => "Piece 1 and its word: three turns of the left disk and two of the right one."
  | 2 => "Piece 2 and its word: two turns of the left disk and three of the right one."
  | _ => "Piece 3 and its word: three turns and three turns back. One end lies exactly on the rim \
      of the left disk, which turns first."

/-- The last caption, for each word. -/
def lastCaption : Nat → String
  | 1 => "Five fifths are a full turn, so the piece has its old direction. It has slid along the \
      chord by 0.618 of the chord's length."
  | 2 => "Five fifths are a full turn, so the piece has its old direction. It has slid along the \
      chord by 0.618 of the chord's length, as far as piece 1."
  | _ => "The turns cancel, so the piece has its old direction. It has slid the other way, by 0.382 \
      of the chord's length."

/-- The point on the rim before the letter `k` comes in. -/
def showRim (i k : Nat) : Clip Num :=
  if (rimEnd? i k).isSome then fadeIn s!"rim{k}" else wait 0

/-- The step of the letter `k`: the bar goes to it, and its disk turns with the piece. -/
def letterStep (i k : Nat) (l : Letter) : Clip Num :=
  let w := (wordPiece i).1
  let rim := if (rimEnd? i k).isSome then [s!"rim{k}"] else []
  beat s!"turn{k + 1}" (letterCaption i k l)
    [ together [
        if k = 0 then fadeIn "bar" |>.during (3 / 10)
        else slide "bar" (vsub (letterSpot w.length k) (letterSpot w.length (k - 1)))
          |>.during (3 / 10),
        changeFan (if k = 0 then none else w[k - 1]?) (some l) ],
      playLetter (s!"copy{i}" :: rim) l moveTime,
      together (rim.map fadeOut),
      showRim i (k + 1) ]

/-- **The word `i`, letter by letter.** -/
def oneWord (i : Nat) : Scene Num :=
  let w := (wordPiece i).1
  let n := w.length
  withPoster (name := "home")
  { title := s!"Word {i}, turn by turn"
    description := s!"Piece {i} of the chord is carried by {n} turns of the two disks and lands on \
      the chord again. The letters of the word stand below, and a bar marks the one that is played."
    width := filmWidth
    frame := { center := (0, -31 / 100), height := 533 / 100, aspect := 660 / 533 }
    stage := fans criticalNear ++ twoDisks criticalNear ++ [1, 2, 3].flatMap pieceOnChord ++
      cutMarks ++ pieceCopy i ++
      (List.range n).filterMap (fun k => (rimEnd? i k).map fun p => rimDot p |>.named s!"rim{k}") ++
      w.zipIdx.map (fun (l, k) => tag (letterSpot n k) (letterTex l) .base |>.textSize letterSize) ++
      [ segment (.pt (vsub (letterSpot n 0 (-14 / 5)) (spot (1 / 4) 0)))
          (.pt (vadd (letterSpot n 0 (-14 / 5)) (spot (1 / 4) 0))) |>.stroke (ink focusRole)
          |>.width 3 |>.named "bar" ]
    play :=
      [beat "start" (firstCaption i) [fadeIn s!"copy{i}", showRim i 0]] ++
      (w.zipIdx.map fun (l, k) => letterStep i k l) ++
      [ beat "home" (lastCaption i)
          [together [changeFan w.getLast? none, fadeOut "bar", fadeIn s!"landed{i}"]] ] }

end TDCSGFigures.Films.Chord

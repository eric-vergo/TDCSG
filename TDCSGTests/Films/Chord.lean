/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Chord
import TDCSGTests.Films.Steps

/-!
# The films of the chapter "The chord that never repeats": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered" changes
one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.Chord

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures TDCSGFigures.Early TDCSGFigures.Films TDCSGFigures.Films.Chord

/-! ### The steps -/

#guard filmErrors Chord.films == []
#guard Chord.films.map (·.name) ==
  ["cut-slide-repeat", "word-1", "word-2", "word-3", "smaller-disks"]
#guard cutSlideRepeat.pauses.map (·.1) == ["fits", "cut", "word1", "word2", "word3", "close",
  "exchange", "bend", "turn", "jump", "many", "open", "home"]
#guard [1, 2, 3].map (fun i => (oneWord i).pauses.length) == [7, 7, 8]

/-- Whether two numbers differ by less than `2⁻²⁰`. -/
def close (x y : Num) : Bool :=
  klt (x - y) (num (1 / 2 ^ 20)) && klt (y - x) (num (1 / 2 ^ 20))

/-- Whether two points differ by less than `2⁻²⁰` in each coordinate. -/
def near (p q : Pt) : Bool := close p.1 q.1 && close p.2 q.2

/-! ### The turns -/

/-- The point `p` after a turn about `c` that the field holds. -/
def turned (c : Pt) (q : Turn) (p : Pt) : Pt :=
  let u := (Scalar.unit? q : Option Pt).getD middle
  let w := vsub p c
  vadd c (w.1 * u.1 - w.2 * u.2, w.1 * u.2 + w.2 * u.1)

/-- The turns that the clips of a film make with the object `n`, in order. -/
def turnsOf (c : Clip Num) (n : String) : List (Pt × Turn) :=
  (c.cues 0).filterMap fun c =>
    match c.clip with
    | .act m (.turn q (some p)) _ _ => if m == n then some (p, q) else none
    | _ => none

/-- The end `t E` of a piece after the turns that the film of the word `i` makes. -/
def carried (i : Nat) (t : QSqrt5) : Pt :=
  (turnsOf (seq (oneWord i).play) s!"copy{i}").foldl (fun p (c, q) => turned c q p) (linePoint t)

/-- Whether the film of the word `i` takes the ends of its piece to the parameters `e`. -/
def landsOn (i : Nat) (e : QSqrt5 × QSqrt5) : Bool :=
  carried i (pieceEnds i).1 == linePoint e.1 && carried i (pieceEnds i).2 == linePoint e.2

-- Each word takes its piece to the image that the exchange gives.
#guard [1, 2, 3].all fun i => landsOn i (imageEnds i)
-- Altered: the piece stays where it was, or lands on the image of the next piece.
#guard [1, 2, 3].all fun i => !landsOn i (pieceEnds i) && !landsOn i (imageEnds (i % 3 + 1))

/-- The turns of the word `i` in the film "Cut, slide, repeat" are those of its letters. -/
def turnsAgree (i : Nat) (w : List Letter) : Bool :=
  turnsOf (seq cutSlideRepeat.play) s!"copy{i}" ==
    w.map fun l => (centerOf (isLeft l), letterTurn l)

#guard turnsAgree 1 word₁ && turnsAgree 2 word₂ && turnsAgree 3 word₃
-- Altered: the word of another piece.
#guard !turnsAgree 1 word₂

-- The points of the chord are those of the exact data, and a letter turns as its film does.
#guard [(1, chordEnd), (-1, -chordEnd)].all fun (t, z) => linePoint (rat t) == pt z
#guard cuts.map (linePoint ·) == [pt cutF, pt cutG]
#guard [Letter.a, .aInv, .b, .bInv].all fun l =>
  turned (centerOf (isLeft l)) (letterTurn l) (pt chordEnd) == pt (l.rotate chordEnd)

-- The drawn radius is below the critical one by less than `2⁻²⁰`.
#guard QSqrt.lt (rat (criticalNear * criticalNear)) threePlusPhi &&
  QSqrt.lt threePlusPhi (rat ((criticalNear + 1 / 2 ^ 20) * (criticalNear + 1 / 2 ^ 20)))

/-- Whether a point lies on the rim of the disk of a letter at the critical radius. -/
def onRim (l : Letter) (p : Pt) : Bool :=
  vnormSq (vsub p (centerOf (isLeft l))) == ofSqrt5 threePlusPhi

/-- The letters of the word `i` that the film shows with a point on the rim. -/
def rimLetters (i : Nat) : List Nat :=
  (List.range (wordPiece i).1.length).filter fun k => (rimEnd? i k).isSome

#guard [1, 2, 3].map rimLetters == [[2, 3], [1, 2], [0, 1, 4, 5]]
#guard [1, 2, 3].all fun i => (rimLetters i).all fun k =>
  ((rimEnd? i k).map (onRim ((wordPiece i).1.getD k .a))).getD false
-- Altered: the disk of the other center.
#guard !((rimEnd? 1 2).map (onRim .a)).getD true

/-! ### The circles -/

/-- The point `p` after the turn of the circle, in floating point. -/
def circleTurn (p : Pt) (q : Rat) : Float × Float :=
  let a := 2 * piFloat * toFloat q
  let x := toFloat (p.1.near 40)
  let y := toFloat (p.2.near 40)
  (x * a.cos - y * a.sin, x * a.sin + y * a.cos)

/-- Whether a turn by `q` brings the pieces of the inner circle beside those of the outer one. -/
def circlesAgree (q : Rat) : Bool :=
  let k := toFloat outer.radius / toFloat inner.radius
  [1, 2, 3].all fun i =>
    let (x, y) := circleTurn (inner.place 1 (partOf (half (pieceEnds i)))) q
    let p := outer.place 1 (partOf (half (imageEnds i)))
    (x * k - toFloat (p.1.near 40)).abs < 1e-5 && (y * k - toFloat (p.2.near 40)).abs < 1e-5

#guard circlesAgree exchangeTurn
-- Altered: the turn in the other direction, and three fifths of a turn.
#guard !circlesAgree (-exchangeTurn) && !circlesAgree (3 / 5)

/-- Whether the walker is on the mark `k` after `k` jumps. -/
def onMark (k : Nat) (q : Rat) : Bool :=
  let (x, y) := circleTurn (markRow.place 1 (mark 0)) (k * q)
  let p := markRow.place 1 (mark k)
  (x - toFloat (p.1.near 40)).abs < 1e-4 && (y - toFloat (p.2.near 40)).abs < 1e-4

#guard (List.range (jumpCount + 1)).all (onMark · exchangeTurn)
-- Altered: with 0.618 for the turn the walker leaves the marks.
#guard !(List.range (jumpCount + 1)).all (onMark · (618 / 1000))
#guard (turnsOf (seq cutSlideRepeat.play) "walker").length == jumpCount
#guard allDistinct markParts && markParts.length == 34

-- The straight rows are the level chord, and a closed row begins and ends at the same point.
#guard near (inner.place 0 (rat 0)) (rowPoint (rat (-1)) upperRow) &&
  near (inner.place 0 (rat 1)) (rowPoint (rat 1) upperRow)
#guard [inner, outer, markRow].all fun c => near (c.place 1 (rat 0)) (c.place 1 (rat 1))
-- Altered: a row that is closed to nine tenths.
#guard !near (inner.place (9 / 10) (rat 0)) (inner.place (9 / 10) (rat 1))

/-- Whether a row stays in the upper and lower edge of the picture while it closes. -/
def staysInFrame (c : Closing) : Bool :=
  closingKeys.all fun b => [rat 0, rat (1 / 2), rat 1].all fun s =>
    let y := (c.place b s).2
    klt y (num (cutFrame.height / 2)) && klt (-y) (num (cutFrame.height / 2))

#guard [inner, outer, markRow].all staysInFrame
-- Altered: a circle that is too large for the picture.
#guard !staysInFrame { outer with radius := 5 / 2 }

/-! ### Smaller disks -/

-- The letters that fail at the radii of the film are those at which the disk just reaches the piece.
#guard [tornRadius, returnRadius].all fun r =>
  (List.range 3).map (fun i => failingTests (rat (r * r)) (i + 1)) == tightTests
#guard [1, 2, 3].map firstMiss == [2, 1, 0]
-- The captions name the disk that turns there, and say that one end stays behind.
#guard [1, 2, 3].map (fun i => ((wordPiece i).1[firstMiss i]?).map diskWord) ==
  [some "right", some "right", some "left"]
#guard [1, 2, 3].all fun i =>
  let (lo, hi) := insidePart tornRadius i (firstMiss i)
  (lo == 0) != (hi == 1)
-- Altered: at the critical radius no end stays behind.
#guard [1, 2, 3].all fun i =>
  (failingTests threePlusPhi i).all (·.1 != firstMiss i)

/-- Whether the word of a piece with the place `k` of the point takes the point to the place `k'`. -/
def oneWordTakes (k k' : Nat) : Bool :=
  [1, 2, 3].any fun i =>
    let t := returnAt k
    let e := pieceEnds i
    !QSqrt.lt t e.1 && !QSqrt.lt e.2 t && carried i t == linePoint (returnAt k')

-- An arc is one whole word. Altered: two arcs are not.
#guard (List.range returnCount).all fun k => oneWordTakes k (k + 1)
#guard (List.range returnCount).all fun k => !oneWordTakes k (k + 2)
-- Altered: at the critical radius no letter fails.
#guard (List.range 3).all fun i => failingTests threePlusPhi (i + 1) == []

/-- The end of the part that the disk takes from the piece `i`, and its distance from the center. -/
def cutDistance (r : Rat) (i : Nat) : Num :=
  let k := firstMiss i
  let (lo, hi) := insidePart r i k
  let c := centerOf (isLeft ((wordPiece i).1.getD k .a))
  vnormSq (vsub (onPiece i k (if lo = 0 then hi else lo)) c)

-- A piece is torn at the rim of the disk that turns. Altered: the rim of another radius.
#guard [1, 2, 3].all fun i => close (cutDistance tornRadius i) (num (tornRadius ^ 2))
#guard [1, 2, 3].all fun i => !close (cutDistance tornRadius i) (num (returnRadius ^ 2))

/-- Whether the parameter `t` lies in one of the gaps at the radius `r`. -/
def inGap (r : Rat) (t : QSqrt5) : Bool :=
  (gaps r).any fun (a, b) => !klt (ofSqrt5 t) a && !klt b (ofSqrt5 t)

-- The first six places are in no gap and the seventh is in one, as `returns_below` says.
#guard (gaps returnRadius).length == 4
#guard (List.range (returnCount + 1)).map (fun k => inGap returnRadius (returnAt k)) ==
  [false, false, false, false, false, false, true]
#guard (returnsBelow (rat (returnRadius ^ 2)) 20).map (·.1) == some returnCount
-- Altered: at the radius 2.14 the seventh place is in no gap.
#guard !inGap (214 / 100) (returnAt returnCount)

/-- The place of the point after the hops, by the half turns of the film. -/
def walkerEnd : Pt :=
  (turnsOf (seq smallerDisks.play) "walker").foldl (fun p (c, q) => turned c q p)
    (levelPoint (num 0))

#guard walkerEnd == levelPoint (ofSqrt5 (returnAt returnCount))
-- Altered: the place before the last hop.
#guard walkerEnd != levelPoint (ofSqrt5 (returnAt (returnCount - 1)))

/-- Whether the inset shows the parameter `t` of the level chord. -/
def isShown (t : Num) : Bool :=
  let reach := num (stopInset.source.height * stopInset.source.aspect / 2)
  let d := (levelPoint t).1 - num stopInset.source.center.1
  klt d reach && klt (-d) reach

-- The point stops strictly inside the gap that the inset shows whole. Altered: the next gap.
#guard klt stopGap.1 (ofSqrt5 (returnAt returnCount)) &&
  klt (ofSqrt5 (returnAt returnCount)) stopGap.2
#guard isShown stopGap.1 && isShown stopGap.2
#guard !isShown ((gaps returnRadius).getD 2 (num 0, num 0)).1

end TDCSGTests.Films.Chord

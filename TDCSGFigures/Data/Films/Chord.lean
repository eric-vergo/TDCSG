/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the films of the chapter on the chord

A point of the chord is `t E` with `E = ζ - ζ²` and `t ∈ [-1, 1]`. The three words cut the chord at
`t = 1 - φ` and `t = 3 - 2φ` and translate the pieces.

* `pieces`, `images`: the three pieces and where they land, for steps 3 to 5 of *Cut, slide,
  repeat*; `wordPath` holds the pieces after every letter.
* `mark`: the marks on the circle of step 7, as parts of a full turn.
* `testDistances`, `failingTests`: the disk tests of the three words, for the film
  *Why it needs this radius*; `returnsBelow` follows the point `0` at a smaller radius.
-/

namespace TDCSGFigures.Films.Chord

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-- The number `m + n φ`. -/
def goldenInt (m n : Int) : QSqrt5 := rat m + phi * rat n

/-- The point `(m + n φ) E` of the line of the chord. -/
def chordPoint (m n : Int) : Zeta5 :=
  (Zeta5.ofInt (m + n) + Zeta5.ofInt n * phiInv) * chordEnd

/-! ### The exchange of the three pieces -/

/-- The ends of the three pieces, each as `(m, n)` for the parameter `m + n φ`. -/
def pieces : List ((Int × Int) × (Int × Int)) :=
  [((-1, 0), (1, -1)), ((1, -1), (3, -2)), ((3, -2), (1, 0))]

/-- The ends of their images: the pieces 1 and 2 move by `2φ - 2`, the piece 3 by `2φ - 4`. -/
def images : List ((Int × Int) × (Int × Int)) :=
  [((-3, 2), (-1, 1)), ((-1, 1), (1, 0)), ((-1, 0), (-3, 2))]

/-- Each word carries its piece onto the listed image, every letter turning the whole piece. The
images fill the chord again: from the end `-E` the piece 3, then the piece 1, then the piece 2,
which reaches the end `E`. -/
theorem words_exchange :
    (List.range 3).all (fun i =>
      let (p, q) := pieces.getD i ((0, 0), (0, 0))
      let (p', q') := images.getD i ((0, 0), (0, 0))
      wordChecks (i + 1) &&
        (wordPath (i + 1)).head? == some (chordPoint p.1 p.2, chordPoint q.1 q.2) &&
        (wordPath (i + 1)).getLast? == some (chordPoint p'.1 p'.2, chordPoint q'.1 q'.2)) = true ∧
      isBetween (-1) 1 (goldenInt (-3) 2) = true ∧
      QSqrt.lt (goldenInt (-3) 2) (goldenInt (-1) 1) = true ∧
      isBetween (-1) 1 (goldenInt (-1) 1) = true := by
  decide +kernel

/-! ### The marks on the circle -/

/-- The parameter `t` of the return number `k` of the point `0`. -/
def returnAt (k : Nat) : QSqrt5 := k.repeat (fun t => (chordStep t).2) (rat 0)

/-- The mark number `k` on the circle, as a part of a full turn: `(t + 1) / 2`. -/
def mark (k : Nat) : QSqrt5 := (returnAt k + rat 1) * rat (1 / 2)

/-- The first 61 marks. -/
def marks : List QSqrt5 := (List.range 61).map mark

/-- Joined at its ends, the chord is a circle, and the exchange is one turn of it by `φ - 1`, about
`0.618` of a full turn: every mark comes from the one before it by adding `φ - 1` or, if this
passes the end of the circle, `φ - 2`. The first 61 marks are different. -/
theorem marks_turn :
    marks.all (fun s => QSqrt.le (rat 0) s && QSqrt.lt s (rat 1)) = true ∧
      (marks.zip marks.tail).all (fun (s, s') =>
        s' == s + goldenInt (-1) 1 || s' == s + goldenInt (-2) 1) = true ∧
      allDistinct marks = true ∧ marks.head? = some (rat (1 / 2)) := by
  decide +kernel

/-! ### A radius slightly below the critical one -/

/-- The disk tests of the word `i` at the critical radius: for each letter, by its number from 0,
the squared distances of the two ends of the piece from the center of the letter. -/
def testDistances (i : Nat) : List (Nat × QSqrt5 × QSqrt5) :=
  let w := (wordPiece i).1
  ((List.range w.length).zip (w.zip (wordPath i))).map fun (k, l, p, q) =>
    (k, (p - l.centre).normSq, (q - l.centre).normSq)

/-- The disk tests of the word `i` that fail at the squared radius `r2`, for a piece moved as at the
critical radius: the number of the letter, and whether the end outside its disk is the one with the
larger parameter. -/
def failingTests (r2 : QSqrt5) (i : Nat) : List (Nat × Bool) :=
  (testDistances i).flatMap fun (k, p, q) =>
    (if QSqrt.lt r2 p then [(k, false)] else []) ++ if QSqrt.lt r2 q then [(k, true)] else []

/-- The tests that hold with equality at the critical radius: the letters 2 and 3 of word 1 at the
cut `(1 - φ) E`; the letters 1 and 2 of word 2 at the same cut; and in word 3 the letters 0 and 1 at
the end `E` and the letters 4 and 5 at the cut `(3 - 2φ) E`. -/
def tightTests : List (List (Nat × Bool)) :=
  [[(2, true), (3, true)], [(1, false), (2, false)],
    [(0, true), (1, true), (4, false), (5, false)]]

/-- Every disk test of the three words either holds with equality at the critical radius, and it is
one of `tightTests`, or has a squared distance of at most `37/2 - 13√5/2`, less than `1.992²`. -/
theorem tests_dichotomy :
    (List.range 3).all (fun i => (testDistances (i + 1)).all fun (k, p, q) =>
      [(p, false), (q, true)].all fun (s, e) =>
        if (tightTests.getD i []).contains (k, e) then s == threePlusPhi
        else QSqrt.le s ⟨37 / 2, -13 / 2⟩) = true ∧
      QSqrt.lt ⟨37 / 2, -13 / 2⟩ (rat (249 / 125 * (249 / 125))) = true := by
  decide +kernel

/-- **Which letter fails first.** At the radii `2`, `2.13`, `2.14` and `2.148`, below the critical
one, the tests that fail are the same, `tightTests`; by `tests_dichotomy` this is so from `1.992` up
to the critical radius. Played in order, word 3 fails at its first letter `a`, at the end `E` of the
chord, which sticks out of the left disk. Word 2 fails at its second letter `b` and word 1 at its
third letter `b⁻¹`, both at the cut `(1 - φ) E`. -/
theorem failing_below :
    [2, 213 / 100, 107 / 50, 537 / 250].all (fun r : Rat =>
      (List.range 3).map (fun i => failingTests (rat (r * r)) (i + 1)) == tightTests) = true ∧
      (tightTests.map fun l => l.head?.map (·.1)) = [some 2, some 1, some 0] ∧
      word₁[2]? == some .bInv ∧ word₂[1]? == some .b ∧ word₃[0]? == some .a := by
  decide +kernel

/-- The parameter `t` at which the chord leaves the left disk of squared radius `r2`, beyond its
midpoint: `|t E + 1|² = r²`, with `|E|² = 5/2 - √5/2` and `Re E = √5/2`. By symmetry it leaves the
right disk at `-t`. -/
def leavesAt (r2 : QSqrt5) : Surd :=
  let inv : QSqrt5 := ⟨1 / 2, 1 / 10⟩
  let b : QSqrt5 := rat 0 - ⟨0, 1 / 2⟩ * inv
  { base := b, roots := [(1, b * b + (r2 - rat 1) * inv)] }

/-- `leavesAt` solves its equation, for `r = 2.14`: with `t = b + √Q`,
`|E|² (b² + Q) + √5 b + 1 = r²` and `2 |E|² b + √5 = 0`. At the critical radius it is `1`, the end
of the chord; at `r = 2.14` it lies between `0.992` and `0.993`. -/
theorem leavesAt_eq :
    chordEnd.normSq = ⟨5 / 2, -1 / 2⟩ ∧ chordEnd.realPart = ⟨0, 1 / 2⟩ ∧
      (let r2 := rat (107 / 50 * (107 / 50))
        let b := (leavesAt r2).base
        let Q := ((leavesAt r2).roots.headD (1, rat 0)).2
        chordEnd.normSq * (b * b + Q) + ⟨0, 1⟩ * b + rat 1 = r2 ∧
          chordEnd.normSq * b * rat 2 + ⟨0, 1⟩ = rat 0 ∧
          sqrtLt Q (rat (993 / 1000) - b) = true ∧ sqrtLt Q (rat (992 / 1000) - b) = false) ∧
      sqrtEq ((leavesAt threePlusPhi).roots.headD (1, rat 0)).2
        (rat 1 - (leavesAt threePlusPhi).base) = true := by
  decide +kernel

/-- The returns of the point `0` to the chord at the squared radius `r2`, up to the first letter
that does not act: the number of returns, then the word and the number of the letter in it; `none`
if `fuel` returns do not meet such a letter. -/
def returnsBelow (r2 : QSqrt5) (fuel : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let mut z := origin
  for k in [0:fuel] do
    let i := (chordStep (returnAt k)).1
    let w := (wordPiece i).1
    let path := trace r2 w z
    for (j, l, y) in (List.range w.length).zip (w.zip path) do
      if !l.covers r2 y then return some (k, i, j)
    z := path.getLast?.getD z
  return none

/-- Below the critical radius the point `0` repeats the exchange only for a while: 6 returns at
`r = 2.13`, then the second letter `b` of word 2 does not act; 16 returns at `r = 2.14`, then the
fifth letter `a⁻¹` of word 3 does not act. -/
theorem returns_below :
    returnsBelow (rat (213 / 100 * (213 / 100))) 20 = some (6, 2, 1) ∧
      returnsBelow (rat (107 / 50 * (107 / 50))) 20 = some (16, 3, 4) := by
  decide +kernel

end TDCSGFigures.Films.Chord

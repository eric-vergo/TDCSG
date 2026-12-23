/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the films of the chapter on infinite orbits of the orders 8, 10 and 12

*Three more chords.* At the critical radius of each order a chord `P + s V`, `0 ≤ s ≤ L`, is cut
into pieces, and a word carries each piece back onto the chord, moved by `α` or by `α - L`.

* `eight`, `twelve` (`ChordExchange`), in `ℚ(√2)²` and `ℚ(√3)²`, with the five and the four words
  of the table of the paper on critical radii; `tenPieces` in `ℤ[ζ₅]`, with three words.
* `ChordExchange.path`: the ends of a piece after every letter of its word.
* `ChordExchange.marks`: the marks on the chord rolled into a circle, as parts of a full turn.

The rotations are proved for every radius from the critical one on in
`TDCSG.Suspension.Partial.eight_rotation` and `twelve_rotation`, with longer words, and
for order 10 in `TDCSG.Ten.applyWord_word₁` and the two theorems after it.

*Smaller and smaller copies* (order 8): `copy k` is the point `p + 4 i (√2 - 1)^(k+1)`
(`TDCSG.CriticalRadius.mem_orbit_pStar_eight_pow`).
-/

namespace TDCSGFigures.Films.OtherChords

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-- A point with coordinates in `ℚ(√d)`. -/
abbrev Pt (d : Nat) := QSqrt d × QSqrt d

/-- The word with the exponents `es`, powers of the two generators in turn, beginning with a power
of `a` if `startsA`. -/
def powers : (startsA : Bool) → (es : List Int) → List Letter
  | _, [] => []
  | s, e :: es =>
    let l : Letter := if s then (if 0 ≤ e then .a else .aInv) else if 0 ≤ e then .b else .bInv
    List.replicate e.natAbs l ++ powers (!s) es

/-- A chord whose pieces are exchanged, at its critical radius. -/
structure ChordExchange (d : Nat) where
  /-- The order of the turns. -/
  order : Nat
  /-- The root `e^{2πi/n}`. -/
  root : Pt d
  /-- The squared critical radius. -/
  radiusSq : QSqrt d
  /-- The beginning `P` of the chord. -/
  start : Pt d
  /-- The direction `V` of the chord. -/
  dir : Pt d
  /-- The length `L` in the parameter `s`. -/
  length : QSqrt d
  /-- The shift `α`. -/
  shift : QSqrt d
  /-- The pieces in order: the parameter of the right end, whether the piece moves by `α - L`
  instead of `α`, and the word. -/
  pieces : List (QSqrt d × Bool × List Letter)

namespace ChordExchange

variable {d : Nat} [QSqrt.NonSquare d] (c : ChordExchange d)

/-- The point with parameter `s`. -/
def point (s : QSqrt d) : Pt d := (c.start.1 + s * c.dir.1, c.start.2 + s * c.dir.2)

/-- The center of the disk of a letter. -/
def centre (l : Letter) : Pt d :=
  match l with
  | .a | .aInv => (QSqrt.ofRat (-1), QSqrt.ofRat 0)
  | .b | .bInv => (QSqrt.ofRat 1, QSqrt.ofRat 0)

/-- The turn of a letter: clockwise by one `n`-th of a full turn for `a` and `b`, counterclockwise
for their inverses. -/
def turn (l : Letter) (z : Pt d) : Pt d :=
  let u : Pt d := match l with
    | .a | .b => (c.root.1, -c.root.2)
    | .aInv | .bInv => c.root
  let o : Pt d := centre l
  let w := cmul (z.1 - o.1, z.2 - o.2) u
  (o.1 + w.1, o.2 + w.2)

/-- The point `z` after `0, 1, 2, …` letters of the word, each letter turning it. -/
def path (w : List Letter) (z : Pt d) : List (Pt d) := w.scanl (fun z l => c.turn l z) z

/-- The parameters of the two ends of the piece `i`. -/
def ends (i : Nat) : QSqrt d × QSqrt d :=
  let rights := QSqrt.ofRat 0 :: c.pieces.map (·.1)
  (rights.getD i (QSqrt.ofRat 0), rights.getD (i + 1) (QSqrt.ofRat 0))

/-- How far the piece `i` moves. -/
def shiftOf (i : Nat) : QSqrt d :=
  if (c.pieces.map (·.2.1)).getD i false then c.shift - c.length else c.shift

/-- The word of the piece `i`. -/
def word (i : Nat) : List Letter := (c.pieces.map (·.2.2)).getD i []

/-- Whether the word of the piece `i` does what the film shows: before every letter both ends of the
piece lie in the closed disk of the letter, so the letter turns the whole piece, and at the end the
piece lies on the chord, moved by `shiftOf i`. -/
def pieceMoves (i : Nat) : Bool :=
  let (s, t) := c.ends i
  let w := c.word i
  let ps := c.path w (c.point s)
  let qs := c.path w (c.point t)
  (w.zip (ps.zip qs)).all (fun (l, p, q) =>
      QSqrt.le (distSq p (centre l)) c.radiusSq && QSqrt.le (distSq q (centre l)) c.radiusSq) &&
    ps.getLast? == some (c.point (s + c.shiftOf i)) &&
    qs.getLast? == some (c.point (t + c.shiftOf i))

/-- One turn of the circle of length `L`: `s + α`, or `s + α - L` if this passes the end. -/
def next (s : QSqrt d) : QSqrt d :=
  if QSqrt.lt (s + c.shift) c.length then s + c.shift else s + c.shift - c.length

/-- The parameters of the first `k` marks, from the point with parameter `s` on. -/
def marks (s : QSqrt d) (k : Nat) : List (QSqrt d) :=
  (List.range k).tail.foldl (fun l _ => l ++ [c.next (l.getLast?.getD s)]) [s]

end ChordExchange

/-! ### Order 8 -/

/-- The chord of order 8, vertical, from the critical point `p = 1 - √2/2 + (1 - 3√2/2) i` on, at
the radius `√(10 - 5√2)`. -/
def eight : ChordExchange 2 where
  order := 8
  root := (⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩)
  radiusSq := ⟨10, -5⟩
  start := (⟨1, -1 / 2⟩, ⟨1, -3 / 2⟩)
  dir := (⟨0, 0⟩, ⟨1, 0⟩)
  length := ⟨4, -2⟩
  shift := ⟨12, -8⟩
  pieces := [
    (⟨-4, 3⟩, false, powers false
      [2, 2, 1, 1, 1, 1, -1, -1, -2, -1, -1, -1, -2, -1, -1, -1, -2, -1, -1]),
    (⟨-8, 6⟩, false, powers false [2, 1, 1, -1, -1, -1, -1, -2, -2, -1, -1, -1, -2, -1, -1, -1, -2,
      -1, -1]),
    (⟨-2, 2⟩, true, powers false [1, -1, -1, -1, -1, -1, 1, 1, 2, 1, 1, -1, -2, -1, 1, 1]),
    (⟨-6, 5⟩, true, powers true [1, 1, 1, -1, -1, 1, -1, -2, -1, 1, 1]),
    (⟨4, -2⟩, true, powers false [-1, -1, -2, -1, -1, -1, -2, -1, -1, -1, -2, -1, -1])]

/-- **Order 8: five words.** They have 24, 24, 18, 12 and 16 letters. Every letter turns its whole
piece, and the pieces land on the chord, the first two moved by `α = 12 - 8√2` and the others by
`α - L = 8 - 6√2`. The last piece ends where the chord ends. -/
theorem eight_exchange :
    (List.range 5).all eight.pieceMoves = true ∧ eight.pieces.length = 5 ∧
      (List.range 5).map (fun i => (eight.word i).length) = [24, 24, 18, 12, 16] ∧
      (List.range 5).all (fun i => QSqrt.lt (eight.ends i).1 (eight.ends i).2) = true ∧
      (eight.ends 4).2 = eight.length ∧ eight.shift - eight.length = ⟨8, -6⟩ ∧
      (eight.ends 1).2 + eight.shift = eight.length := by
  decide +kernel

/-- Rolled up, the exchange is a turn by `α / L = 2 - √2` of the circle, between `0.585` and
`0.586`: `α = (2 - √2) L`. The first 60 marks of the point `p` are different and lie on the chord.
The radius is between `1.711` and `1.712`. -/
theorem eight_turn :
    eight.shift = ⟨2, -1⟩ * eight.length ∧
      isBetween (585 / 1000) (586 / 1000) (⟨2, -1⟩ : QSqrt 2) = true ∧
      allDistinct (eight.marks (QSqrt.ofRat 0) 60) = true ∧
      (eight.marks (QSqrt.ofRat 0) 60).length = 60 ∧
      (eight.marks (QSqrt.ofRat 0) 60).all
        (fun s => QSqrt.le (QSqrt.ofRat 0) s && QSqrt.lt s eight.length) = true ∧
      isBetween (1711 / 1000 * (1711 / 1000)) (1712 / 1000 * (1712 / 1000)) eight.radiusSq =
        true := by
  decide +kernel

/-! ### Order 12 -/

/-- The chord of order 12, from the point `(2 - √3)(1 - 2i)` in the direction `-1 - √3/2 + i/2`, at
the radius `√(40 - 22√3)`. -/
def twelve : ChordExchange 3 where
  order := 12
  root := (⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩)
  radiusSq := ⟨40, -22⟩
  start := (⟨2, -1⟩, ⟨-4, 2⟩)
  dir := (⟨-1, -1 / 2⟩, ⟨1 / 2, 0⟩)
  length := ⟨-24, 14⟩
  shift := ⟨14, -8⟩
  pieces := [
    (⟨-19, 11⟩, false, powers true [-1, -1, -1, -1, -1, -2, -1, -1, -1, -1, 1, 1, -1, 1, 2, 2, 1, 1,
      1, 1, 1]),
    (⟨-38, 22⟩, false, powers false [1, 1, 1, 1, -1, -1, 1, -1, -2]),
    (⟨-5, 3⟩, true, powers false [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1,
      1, 1, -1, 1, 1, -1, -1, -2]),
    (⟨-24, 14⟩, true, powers false [1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1,
      1, -1, -1, 1, 1, 1, 1, 1, 1, 2, 2])]

/-- **Order 12: four words.** They have 24, 10, 28 and 32 letters. Every letter turns its whole
piece, and the pieces land on the chord, the first two moved by `α = 14 - 8√3` and the others by
`α - L = 38 - 22√3`. -/
theorem twelve_exchange :
    (List.range 4).all twelve.pieceMoves = true ∧ twelve.pieces.length = 4 ∧
      (List.range 4).map (fun i => (twelve.word i).length) = [24, 10, 28, 32] ∧
      (List.range 4).all (fun i => QSqrt.lt (twelve.ends i).1 (twelve.ends i).2) = true ∧
      (twelve.ends 3).2 = twelve.length ∧ twelve.shift - twelve.length = ⟨38, -22⟩ ∧
      (twelve.ends 1).2 + twelve.shift = twelve.length := by
  decide +kernel

/-- Rolled up, the exchange is a turn by `α / L = √3/3` of the circle, between `0.577` and `0.578`.
The first 60 marks of the point at the beginning are different. The radius is between `1.376` and
`1.377`. -/
theorem twelve_turn :
    twelve.shift = ⟨0, 1 / 3⟩ * twelve.length ∧
      isBetween (577 / 1000) (578 / 1000) (⟨0, 1 / 3⟩ : QSqrt 3) = true ∧
      allDistinct (twelve.marks (QSqrt.ofRat 0) 60) = true ∧
      (twelve.marks (QSqrt.ofRat 0) 60).length = 60 ∧
      isBetween (1376 / 1000 * (1376 / 1000)) (1377 / 1000 * (1377 / 1000)) twelve.radiusSq =
        true := by
  decide +kernel

/-! ### Order 10 -/

/-- The turn of a letter by a tenth of a full turn, on `ℤ[ζ₅]`: `e^{2πi/10} = -ζ³`, and its inverse
is `-ζ²`. -/
def turnTen (l : Letter) (z : Zeta5) : Zeta5 :=
  let u := match l with
    | .a | .b => -zeta 2
    | .aInv | .bInv => -zeta 3
  l.centre + (z - l.centre) * u

/-- The point `z` after `0, 1, 2, …` letters of the word. -/
def pathTen (w : List Letter) (z : Zeta5) : List Zeta5 := w.scanl (fun z l => turnTen l z) z

/-- The three pieces of the chord of order 10, with their words and the ends of their images. -/
def tenPieces : List (List Letter × (Zeta5 × Zeta5) × (Zeta5 × Zeta5)) := wordsTen.zip piecesTen

/-- **Order 10: three words**, of 4, 4 and 6 letters: every letter turns its whole piece, and the
pieces land on the listed images. The radius `√(4 - φ)` is between `1.543` and `1.544`. -/
theorem ten_exchange :
    tenPieces.all (fun (w, (p, q), (p', q')) =>
      (w.zip ((pathTen w p).zip (pathTen w q))).all (fun (l, y, z) =>
          QSqrt.le (y - l.centre).normSq fourMinusPhi &&
            QSqrt.le (z - l.centre).normSq fourMinusPhi) &&
        (pathTen w p).getLast? == some p' && (pathTen w q).getLast? == some q') = true ∧
      tenPieces.map (·.1.length) = [4, 4, 6] ∧
      isBetween (1543 / 1000 * (1543 / 1000)) (1544 / 1000 * (1544 / 1000)) fourMinusPhi =
        true := by
  decide +kernel

/-- The length `2√5` of the chord of order 10 in the unit `ζ²`. -/
def tenLength : QSqrt5 := ⟨0, 2⟩

/-- The shift `2φ - 2` of its exchange. -/
def tenShift : QSqrt5 := ⟨-1, 1⟩

/-- The parameters `s` of the first `k` marks of the point `0`, which is at `s = √5`, the middle of
the chord. -/
def tenMarks (k : Nat) : List QSqrt5 :=
  (List.range k).tail.foldl (fun l _ =>
    let t := l.getLast?.getD (rat 0) + tenShift
    l ++ [if QSqrt.lt t tenLength then t else t - tenLength]) [⟨0, 1⟩]

/-- Rolled up, the exchange of order 10 is a turn by `(φ - 1)/√5` of the circle, between `0.276` and
`0.277`. The first 60 marks of the point `0` are different. -/
theorem ten_turn :
    tenShift = ⟨1 / 2, -1 / 10⟩ * tenLength ∧
      (⟨1 / 2, -1 / 10⟩ : QSqrt5) * ⟨0, 1⟩ = phi - rat 1 ∧
      isBetween (276 / 1000) (277 / 1000) (⟨1 / 2, -1 / 10⟩ : QSqrt5) = true ∧
      allDistinct (tenMarks 60) = true ∧ (tenMarks 60).length = 60 := by
  decide +kernel

/-! ### Smaller and smaller copies -/

/-- The parameter `4 (√2 - 1)^(k+1)` of the point `k` of the second film on the line of the chord of
order 8. -/
def copyHeight (k : Nat) : QSqrt 2 := (k + 1).repeat (· * ⟨-1, 1⟩) ⟨4, 0⟩

/-- The point `p + 4 i (√2 - 1)^(k+1)`. -/
def copy (k : Nat) : Pt 2 := eight.point (copyHeight k)

/-- The points lie above the critical point `p` on the line of the chord. Each is `√2 - 1` times as
far from `p` as the one before it, so a zoom about `p` by `√2 + 1`, between `2.414` and `2.415`,
carries each point to the one before it. They are the points `orbit8 k`, in coordinates. -/
theorem copies_scale :
    (List.range 8).all (fun k =>
      (copy k).1 == eight.start.1 &&
        copyHeight (k + 1) * ⟨1, 1⟩ == copyHeight k && QSqrt.lt ⟨0, 0⟩ (copyHeight k)) = true ∧
      isBetween (2414 / 1000) (2415 / 1000) (⟨1, 1⟩ : QSqrt 2) = true ∧
      (List.range 3).all (fun k => (orbit8 k).coords8 == copy k) = true := by
  decide +kernel

/-- The points `1`, `3` and `5` are marks of the point `p`: after `1`, `7` and `41` turns of the
circle. The point `0` lies beyond the end of the chord. -/
theorem copies_marks :
    let ms := eight.marks (QSqrt.ofRat 0) 42
    ms[1]? = some (copyHeight 1) ∧ ms[7]? = some (copyHeight 3) ∧ ms[41]? = some (copyHeight 5) ∧
      QSqrt.lt eight.length (copyHeight 0) = true := by
  decide +kernel

end TDCSGFigures.Films.OtherChords

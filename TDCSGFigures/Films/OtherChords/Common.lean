/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.OtherChords
import TDCSGFigures.Films.Style

/-!
# Common tools of the films of the orders 8, 10 and 12

The two films of this chapter are over `ℚ(√2)`, which holds the turns by an eighth and all points of
order 8. The numbers of the other orders, and the directions of points on a circle, are not in this
field; they are replaced by rational numbers less than `2⁻²⁰` from them (`rough`, `unitNear`).

## Main definitions

* `Num8`, `Pt8`, `n8`: the numbers of the films.
* `rough`, `rootNear`, `unitNear`: rational numbers close to a number of `ℚ(√d)`, to the square root
  of one, and to a unit vector.
* `Scaled`: a copy of the plane, moved and scaled.
* `turningDisk`, `rimMarks`, `wordTape`, `turnClip`: the two disks and the letters of a word.
-/

namespace TDCSGFigures.Films.OtherChords

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early TDCSGFigures.Examples

/-- The numbers of the films of this chapter. -/
abbrev Num8 := QSqrt 2

/-- A point of the films of this chapter. -/
abbrev Pt8 := Num8 × Num8

/-- A rational number. -/
def n8 (q : Rat) : Num8 := QSqrt.ofRat q

/-- A rational number close to `a + b √d`: the root is rounded (`sqrtNear`). -/
def rough {d : Nat} (x : QSqrt d) : Rat := x.a + x.b * sqrtNear d

/-- A rational number close to the square root of `x`. -/
def rootNear {d : Nat} (x : QSqrt d) : Rat := sqrtNear (rough x)

/-- `q` rounded down to a multiple of `2⁻³²`. -/
def rounded32 (q : Rat) : Rat := (q * 2 ^ 32).floor / 2 ^ 32

/-- The sum of the first terms of the series of the sine (from `t = x`, `k = 1`) or of the cosine
(from `t = 1`, `k = 0`), where `x2` is `x²`. -/
def series (x2 : Rat) : (fuel k : Nat) → (t : Rat) → Rat
  | 0, _, _ => 0
  | n + 1, k, t => t + series x2 n (k + 2) (rounded32 (-t * x2 / ((k + 1) * (k + 2))))

/-- `2π`, less than `10⁻¹²` from it. -/
def twoPi : Rat := 6283185307180 / 10 ^ 12

/-- A rational point close to the unit vector at the part `q` of a full turn, counterclockwise from
the right. -/
def unitNear (q : Rat) : Rat × Rat :=
  let q := q - (q + 1 / 2).floor
  let x := rounded32 (q * twoPi)
  (series (rounded32 (x * x)) 14 0 1, series (rounded32 (x * x)) 14 1 x)

/-! ### Copies of the plane -/

/-- A copy of the plane in the picture: its origin and its scale. -/
structure Scaled where
  /-- Where the point `0` is. -/
  origin : Rat × Rat
  /-- The scale. -/
  scale : Rat

namespace Scaled

/-- The place of the point `z`. -/
def at8 (m : Scaled) (z : Pt8) : Pt8 :=
  (n8 m.origin.1 + n8 m.scale * z.1, n8 m.origin.2 + n8 m.scale * z.2)

/-- The place of the point `z`, with coordinates in another field, rounded. -/
def near {d : Nat} (m : Scaled) (z : QSqrt d × QSqrt d) : Pt8 := m.at8 (n8 (rough z.1), n8 (rough z.2))

/-- The clips that bring what is drawn in the copy `m` to the copy `m'`: a scaling about the origin
of `m`, with a slide. -/
def to (m m' : Scaled) (name : String) : Clip Num8 :=
  together [scaleAbout name (m.at8 (at_ 0 0)) (m'.scale / m.scale),
    slide name (at_ (m'.origin.1 - m.origin.1) (m'.origin.2 - m.origin.2))]

end Scaled

/-! ### The disks and the letters -/

/-- The role of the disk of the letter. -/
def letterRole : Letter → String
  | .a | .aInv => leftRole
  | .b | .bInv => rightRole

/-- Whether the letter turns the left disk. -/
def isLeft : Letter → Bool
  | .a | .aInv => true
  | .b | .bInv => false

/-- The turn of a letter of order 8. -/
def letterTurn : Letter → Turn
  | .a | .b => -1 / 8
  | .aInv | .bInv => 1 / 8

/-- The letter as a formula. -/
def letterTex : Letter → String
  | .a => "a"
  | .b => "b"
  | .aInv => "a^{-1}"
  | .bInv => "b^{-1}"

/-- The point `-1` or `1`, about which the letter turns. -/
def letterCenter (l : Letter) : Pt8 := if isLeft l then at_ (-1) 0 else at_ 1 0

/-- The two circles of the radius `r` in the copy `m`. -/
def twoDisks (m : Scaled) (r : Rat) : List (Elem Num8) :=
  [ disk (.pt (m.at8 (at_ (-1) 0))) (n8 (m.scale * r)) |>.stroke (ink leftRole),
    disk (.pt (m.at8 (at_ 1 0))) (n8 (m.scale * r)) |>.stroke (ink rightRole) ]

/-- Eight short marks inside the rim of the disk of the letter `l`, of the radius `r`: they show that
the disk turns. A turn by an eighth takes each to the next. -/
def rimMarks (m : Scaled) (r : Rat) (l : Letter) : Elem Num8 :=
  let c := letterCenter l
  let at' := fun (k : Nat) (e : Rat) =>
    m.at8 (vadd c (vsmul (n8 e) (((Scalar.unit? ((k : Rat) / 8)).getD (at_ 0 0) : Pt8))))
  scope ((List.range 8).map fun k =>
    Picture.segment (.pt (at' k (r - 11 / 100 / m.scale))) (.pt (at' k r)) |>.width (8 / 5)
      |>.stroke (ink (letterRole l)))

/-- The name of the marks of the disk of the letter. -/
def marksName (l : Letter) : String := if isLeft l then "turnA" else "turnB"

/-- The two disks with their marks, as the objects `diskA`, `diskB`, `turnA` and `turnB`. -/
def turningDisks (m : Scaled) (r : Rat) : List (Elem Num8) :=
  ((twoDisks m r).zip ["diskA", "diskB"]).map (fun (e, n) => e.named n) ++
    [Letter.a, .b].map fun l => rimMarks m r l |>.named (marksName l)

/-- The letter `l` turns its disk in the copy `m`, with the object `n` on it. -/
def turnClip (m : Scaled) (n : String) (l : Letter) (d : Rat) : Clip Num8 :=
  let c := m.at8 (letterCenter l)
  allIn d [turnAbout (marksName l) c (letterTurn l), turnAbout n c (letterTurn l)]

/-- The letters of the word `w` in a row, `gap` apart, with its middle at `c`: the objects
`NAME0`, `NAME1`, …. -/
def wordTape (name : String) (w : List Letter) (c : Rat × Rat) (gap : Rat) : List (Elem Num8) :=
  w.zipIdx.map fun (l, i) =>
    node "" s!"${letterTex l}$" |>.pos (.pt (at_ (c.1 + gap * (i - ((w.length : Rat) - 1) / 2)) c.2))
      .base |>.innerSep 0 |>.textInk (ink (letterRole l)) |>.named s!"{name}{i}"

/-- The short bar under the first letter of a tape. -/
def tapeBar (w : List Letter) (c : Rat × Rat) (gap : Rat) : Elem Num8 :=
  let x := c.1 - gap * (((w.length : Rat) - 1) / 2)
  Picture.segment (.pt (at_ (x - 1 / 10) (c.2 - 1 / 10))) (.pt (at_ (x + 1 / 10) (c.2 - 1 / 10)))
    |>.width 3 |>.stroke (ink focusRole)

/-- The word `w` turns the object `n`, letter by letter, `d` seconds each, and the bar `bar` goes
along under the letters, `gap` apart. -/
def playWord (m : Scaled) (n bar : String) (w : List Letter) (gap d : Rat) : List (Clip Num8) :=
  w.zipIdx.map fun (l, i) =>
    together ((if i = 0 then [] else [slide bar (at_ gap 0) |>.during (d / 2)]) ++ [turnClip m n l d])

/-- A word with powers, as a formula: `b^{2}a^{2}bab…`. -/
def powersTex : List Letter → String
  | [] => ""
  | l :: w =>
    let k := (w.takeWhile (· == l)).length
    let rest := powersTex (w.drop k)
    let base := match l with | .a | .aInv => "a" | .b | .bInv => "b"
    let e : Int := match l with | .a | .b => (k + 1 : Nat) | _ => -((k + 1 : Nat) : Int)
    (if e = 1 then base else base ++ "^{" ++ toString e ++ "}") ++ rest
termination_by w => w.length
decreasing_by simp; omega

end TDCSGFigures.Films.OtherChords

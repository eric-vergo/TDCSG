/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Style

/-!
# A disk that turns

A disk without a pattern looks the same after a turn, so a film shows a `wheel` over a disk while the
disk turns: five spokes, with the sector darker in which the followed point lies. A turn by a fifth
brings the dark sector to the place of the next one.

## Main definitions

* `unitAt`, `wheel`, `discRole`, `discCentre`, `fifth`: a disk with its spokes, and its turn.
* `lensTint`: the part that two disks share.
* `instQuickNum`: the floating-point values of the numbers.
* `landing`: the mark of a place where the point has been.
-/

namespace TDCSGFigures.Films

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early

/-! ### Fast floating-point values -/

/-- The floating-point value of a rational number. Numbers with a numerator and a denominator less than
`2⁵³` are divided by the processor. -/
def quickFloat (q : Rat) : Float :=
  if q.num.natAbs < 2 ^ 53 && q.den < 2 ^ 53 then
    let x := q.num.natAbs.toUInt64.toFloat / q.den.toUInt64.toFloat
    if q.num < 0 then -x else x
  else toFloat q

/-- The multiple of `2⁻¹⁶` next to the number: a number with few digits, less than `2⁻¹⁵` from it. -/
def shortened (x : Num) : Rat := (x.near 24 * 2 ^ 16 + 1 / 2).floor / 2 ^ 16

/-- The number `2 cos 18°` that generates the field, as a floating-point number. -/
def generatorFloat : Float := toFloat generatorNear

/-- The floating-point value of a number, for the writer of the pictures, with the operations of the
processor. A picture with thousands of points is drawn several times faster than with
`instApproxNum`; the two differ by rounding alone, which `TDCSGTests.Films.FrontAndTwoDisks`
checks. -/
instance (priority := high + 1) instQuickNum : Approx Num :=
  ⟨fun x => x.coeffs.foldr (fun a v => quickFloat a + v * generatorFloat) 0⟩

/-! ### The pieces -/

/-- The unit vector at the multiple `k / 20` of a full turn. -/
def unitAt (k : Nat) : Pt := unitVectors.getD (k % 20) (0, 0)

/-- The color role of the disk that a letter turns. -/
def discRole : Letter → String
  | .a | .aInv => leftRole
  | .b | .bInv => rightRole

/-- The center of the disk that a letter turns. -/
def discCentre (l : Letter) : Pt := place (.ofZeta l.centre)

/-- A turn by a fifth, clockwise: that of the letters `a` and `b`. -/
def fifth : Turn := -1 / 5

/-- The disk of the letter `l` with the radius `r`, lightly tinted, with five spokes. The darker sector
has its middle in the direction `k / 20` of a full turn. -/
def wheel (l : Letter) (r : Rat) (k : Nat) : Elem Num :=
  let c := discCentre l
  let i := ink (discRole l)
  let rimAt := fun (m : Nat) => vadd c (vsmul (num r) (unitAt m))
  scope
    [ region (disk (.pt c) (num r)) i (7 / 100),
      region (draw (Path.start (.pt c) |>.lineTo (.pt (rimAt (k + 18)))
        |>.arcTo (.pt c) (.pt (rimAt (k + 2))) |>.close)) i (17 / 100),
      draw (.segs ((List.range 5).flatMap fun j =>
        [.move (.pt c), .line (.pt (rimAt (k + 2 + 4 * j)))]))
        |>.stroke i |>.width 1 |>.strokeOpacity (1 / 2) ]

/-- The part that the disks of the radius `r` about `-1` and `1` share. -/
def lensTint (r : Rat) : Elem Num :=
  region (disk (.pt (spot (-1) 0)) (num r)) (ink lensRole) (1 / 4)
    |>.clip (.disk (.pt (spot 1 0)) (num r))

/-- The mark of a place where the point has been, of the size `d` points. Its color is that of the
scope around it, so that a clip can paint it. -/
def landing (p : Pt) (d : Rat := 6) : Elem Num :=
  scope [node "" "" |>.pos (.pt p) |>.shape .circle |>.innerSep 0 |>.minSize d d |>.stroke .page
    |>.width 1] |>.paint (.flat (ink focusRole) true)

end TDCSGFigures.Films

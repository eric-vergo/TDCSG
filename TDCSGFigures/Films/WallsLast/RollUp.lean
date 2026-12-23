/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Walls
import TDCSGFigures.Films.Style

/-!
# The line that rolls up, and the tower of floors

What the films "Walls keep coming" and "No walls left" share.

**The line.** The horizontal line through the center of the window carries the points where the
lines of a comb cross it, one spacing `L` apart, and the strip. It is rolled up on a circle of the
circumference `L` (`rolled`): the point at the distance `s L` from the center goes to the
angle `b s` of a full turn on a circle, and `b` runs from `0`, the straight line, to `1`, where all
points of a comb are one point. The length along the line is kept, up to one factor for the whole
picture, which grows with `b`. The center of the window is then at the bottom of the circle, and
the part that the strip does not cover is at the top.

**The tower.** The floors `-13, …, 13` are shelves one above the other, as in the film "The walk
meets a wall". A linear map lowers the tower when more floors are to be seen.

Which floors are walls is decided exactly (`wallsAmong`). A point of the circle is drawn at a
rational place less than `10⁻⁶` from its own.

## Main definitions

* `instQuickNum`: the floating-point values of the numbers.
* `rolled`, `rolledPart`, `rolledPoint`: the line on its way to the circle.
* `placeOn`, `arcPart`, `onCircle`: the point of a floor, half of the free arc, the places on the
  circle.
* `shelfAt`, `towerFrame`, `towerShelves`, `wallBar`, `floorTag`: the tower.
-/

namespace TDCSGFigures.Films.WallsLast

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Films.Walls

/-! ### Fast floating-point values -/

/-- The floating-point value of a rational number. Numbers with a numerator and a denominator less
than `2⁵³` are divided by the processor. -/
def quickFloat (q : Rat) : Float :=
  if q.num.natAbs < 2 ^ 53 && q.den < 2 ^ 53 then
    let x := q.num.natAbs.toUInt64.toFloat / q.den.toUInt64.toFloat
    if q.num < 0 then -x else x
  else toFloat q

/-- The number `2 cos 18°` that generates the field, as a floating-point number. -/
def generatorFloat : Float := toFloat generatorNear

/-- The floating-point value of a number, for the writer of the pictures, with the operations of the
processor. It differs from that of `instApproxNum` by rounding alone, which the tests check, and
takes far less time. -/
scoped instance (priority := high + 1) instQuickNum : Approx Num :=
  ⟨fun x => x.coeffs.foldr (fun a v => quickFloat a + v * generatorFloat) 0⟩

/-! ### The line that rolls up -/

/-- A rational number less than `2⁻⁴⁰` below a number of `ℚ(√5)`. -/
def rational (q : QSqrt5) : Rat := (ofSqrt5 q).near 40

/-- The spacing `L`, rounded. -/
def spacing : Rat := rational period

/-- The radius of the circle in the picture. -/
def ringRadius : Rat := 6 / 5

/-- The number rounded down to a multiple of `2⁻³⁰`. -/
def short (q : Rat) : Rat := ((q * 2 ^ 30).floor : Rat) / 2 ^ 30

/-- The number `2π`, rounded. -/
def fullTurn : Rat := short Near.twoPi

/-- By how much the spacing is enlarged at the end, less `1`. -/
def lastGrowth : Rat := short (fullTurn * ringRadius / spacing - 1)

/-- How much the spacing is enlarged when the line is rolled up to the part `b`: from `1` to the
factor with which the circle of the circumference `L` has the radius `ringRadius`. -/
def growth (b : Rat) : Rat := 1 + lastGrowth * b * b * b

/-- The number of the picture that a floating-point value gives, a multiple of `2⁻³⁰`. -/
def ofFloat (x : Float) : Rat := (x * 1073741824).floor.toInt64.toInt / (2 ^ 30 : Rat)

/-- The cosine and the sine of the turn `t`, in floating point. The writer asks for some hundred of
them for each picture. -/
def direction (t : Rat) : Float × Float :=
  let a := toFloat t * 6.283185307179586
  (a.cos, a.sin)

/-- The place of the point `s L` of the line that is rolled up to the part `b`, and the direction of
the line there. The place `0` goes down to the bottom of the circle, fast at first, so that the line
stays in the picture while it bends up. -/
def rolled (b s : Rat) : (Rat × Rat) × (Rat × Rat) :=
  let unit := growth b * spacing
  let low := ringRadius * (1 - (1 - b) * (1 - b) * (1 - b))
  if b = 0 then ((short (unit * s), 0), (1, 0))
  else
    let r := toFloat (unit / (fullTurn * b))
    let d := direction (b * s)
    ((ofFloat (r * d.2), ofFloat (r * (1 - d.1) - toFloat low)), (ofFloat d.1, ofFloat d.2))

/-- The point of `rolled`. -/
def rolledPoint (b s : Rat) : Pt := spot (rolled b s).1.1 (rolled b s).1.2

/-- The part of the line from `lo L` to `hi L`, rolled up to the part `b`: `n` cubic curves, each of
which is less than a hundredth of a point from its arc for parts up to an eighth of a turn. -/
def rolledPart (b lo hi : Rat) (n : Nat) : Elem Num :=
  let step := (hi - lo) / n
  -- a quarter of the angle of one curve, and the length of its two handles
  let x := short (fullTurn * b * step / 4)
  let h := short (growth b * spacing * step / 3 * (1 + x * x / 3 + 2 * x * x * x * x / 15))
  let at_ := fun (i : Nat) => rolled b (lo + step * i)
  let handle := fun (p : (Rat × Rat) × (Rat × Rat)) (e : Rat) =>
    let q := vadd p.1 (vsmul (e * h) p.2)
    Coord.pt (spot (short q.1) (short q.2))
  let point := fun (p : (Rat × Rat) × (Rat × Rat)) => Coord.pt (spot p.1.1 p.1.2)
  draw <| (List.range n).foldl (init := Path.start (point (at_ 0))) fun path i =>
    path.cubicTo (handle (at_ i) 1) (handle (at_ (i + 1)) (-1)) (point (at_ (i + 1)))

/-- What follows tracked values at the opacity `o`, which is not computed while `o` is zero. -/
def shown (o : Rat) (es : Unit → List (Elem Num)) : Elem Num :=
  showing o (if o = 0 then [] else es ())

/-- How far the line is drawn to each side, in spacings. -/
def tapeEnd : Rat := 5 / 2

/-- The part of the line that is drawn: once it goes around the circle, only one time around. What
is wound on top of that lies on the same circle. -/
def tape (b : Rat) : Elem Num :=
  let e := if b * tapeEnd * 2 ≤ 1 then tapeEnd else 1 / (2 * b)
  rolledPart b (-e) e 16 |>.width (8 / 5)

/-- The strip on the line, to the part `half` of a spacing on each side of the center. -/
def tapeStrip (b half : Rat) : Elem Num :=
  rolledPart b (-half) half 8 |>.stroke (ink focusRole) |>.width 5

/-- The length of a point of the page in the picture. The view of the films keeps its height. -/
def pagePoint : Rat := 46 / 10 / filmWidth

/-- Black disks of `d` points about the points `ps`, with a rim in the color of the page, as one
path. The writer follows each shape by itself, and an outline is cheaper for it than a marker. -/
def blackDisks (ps : List Pt) (d : Rat) : Elem Num :=
  let r := num (d / 2 * pagePoint)
  draw (.segs (ps.map fun p => .circle (.pt p) (.pt (p.1 + r, p.2))))
    |>.paint (.flat .ink true) |>.stroke .page |>.width 1

/-- The points of a comb on the line: those that are `s + k` spacings from the center, for `k` in
`ks`. -/
def tapePoints (b s : Rat) (ks : List Int) : Elem Num :=
  blackDisks (ks.map fun (k : Int) => rolledPoint b (s + k)) 12

/-! ### The circle -/

/-- The place of the point of the floor `m` on the circle, as a part of the circumference counted
from the bottom, rounded. -/
def placeOn (x : Rat) (j : Nat) (m : Int) : Rat :=
  ((circlePlace x j m).map rational).getD 0

/-- Half of the arc that the strip leaves free at the squared radius `r2`, as a part of the
circumference, rounded. -/
def arcPart (r2 : QSqrt5) : Rat := rational (arcHalf r2)

/-- By how much half of the free arc gets shorter when `r²` grows by `1`: `1 / (16 L)`. -/
def arcSlope : Rat := rational (⟨0, 2 / 5⟩ * rat (1 / 16))

/-- Half of the free arc at the radius `0`. -/
def arcStart : Rat := arcPart (rat 0)

/-- `arcPart` for the rational radius `r`. It is `(3 + φ - r²) / (16 L)`. -/
def arcOf (r : Rat) : Rat := arcStart - arcSlope * r * r

/-- The point at the part `s` of the circumference, counted from the bottom, at the distance `d`
from the middle of the circle. -/
def onCircle (s : Rat) (d : Rat := ringRadius) : Pt :=
  vsmul (num (d / ringRadius)) (rolledPoint 1 s)

/-- The whole circle in the color of the strip. The free arc is drawn over it. -/
def ring : Elem Num :=
  disk (.pt middle) (num ringRadius) |>.stroke (ink focusRole) |>.width 5

/-- The arc of the circle that the strip leaves free, `a` to each side of the top. -/
def freeArc (a : Rat) (w : Rat := 7) : Elem Num :=
  rolledPart 1 (1 / 2 - a) (1 / 2 + a) 4 |>.stroke (ink goodRole) |>.width w

/-- The mark of a floor on the circle, of the size `d`. -/
def floorMark (s : Rat) (d : Rat := 8) : Elem Num := blackDisks [onCircle s] d

/-- The regions with the corners `cs`, filled with `i`, as one path. Many lines are drawn as thin
regions, since the writer of the page makes a path with several lines a shape for each line, and
draws all shapes again at every time at which it looks. -/
def filled (cs : List (List Pt)) (i : Ink) : Elem Num :=
  draw (.segs (cs.flatMap fun ps =>
    ps.zipIdx.map (fun (p, k) => if k = 0 then .move (.pt p) else .line (.pt p)) ++ [.close]))
    |>.paint (.flat i true) |>.noStroke

/-- The marks of floors on the circle where many marks are: lines across the circle, one point of the page
wide. -/
def floorTicks (places : List Rat) : Elem Num :=
  let a := short (pagePoint / (2 * fullTurn * ringRadius))
  filled (places.map fun s =>
    [(s - a, -1), (s + a, -1), (s + a, 1), (s - a, 1)].map fun (t, e) =>
      onCircle t (ringRadius + e * (7 / 100))) .ink

/-- A floor as a word, with a true minus sign. -/
def signed (m : Int) : String := toString m |>.replace "-" "$-$"

/-- The mark of a wall on the circle, with a ring around it and the number of the floor outside. The
number stands `aside` of the circumference farther on than the mark. -/
def wallMark (s : Rat) (m : Int) (aside : Rat := 0) : List (Elem Num) :=
  [ floorMark s 13, floorMark s,
    tag (onCircle (s + aside) (ringRadius + 23 / 100)) (signed m) .center (ink goodRole) ]

/-! ### The tower -/

/-- The sides of the tower. -/
def towerLeft : Rat := 9 / 5
@[inherit_doc towerLeft] def towerRight : Rat := 5 / 2

/-- The height of the floors `±reach` of the tower. -/
def towerTop : Rat := 3 / 2

/-- The height of the floor `m` when the tower shows the floors from `-reach` to `reach`. -/
def shelfAt (reach : Rat) (m : Rat) : Rat := towerTop * m / reach

/-- The number of the highest floor of the tower at the start. -/
def reach : Rat := 13

/-- The horizontal line of the floor `m`. -/
def shelfLine (reach : Rat) (m : Int) : Elem Num :=
  segment (.pt (spot towerLeft (shelfAt reach m))) (.pt (spot towerRight (shelfAt reach m)))

/-- The horizontal lines of the floors `ms`, `w` points wide, in the ink `i`. -/
def shelfLines (reach : Rat) (ms : List Int) (i : Ink) (w : Rat) : Elem Num :=
  let h := w / 2 * pagePoint
  filled (ms.map fun (m : Int) =>
    let y := shelfAt reach m
    [spot towerLeft (y - h), spot towerRight (y - h), spot towerRight (y + h),
      spot towerLeft (y + h)]) i

/-- The floors `ms` as walls, as one path. -/
def wallBars (reach : Rat) (ms : List Int) : Elem Num :=
  shelfLines reach ms (ink goodRole) 3

/-- The floor `m` as a wall. -/
def wallBar (reach : Rat) (m : Int) : Elem Num :=
  shelfLine reach m |>.stroke (ink goodRole) |>.width 4

/-- The number of the floor `m` at the right of the tower, `up` higher than the floor. -/
def floorTag (reach : Rat) (m : Int) (i : Ink := .ink) (up : Rat := 0) : Elem Num :=
  tag (spot (towerRight + 1 / 10) (shelfAt reach m + up)) (signed m) .west i

/-- The two sides of the tower, a little higher than its floors, with its name. -/
def towerFrame : List (Elem Num) :=
  [towerLeft, towerRight].map (fun x =>
    segment (.pt (spot x (-towerTop - 1 / 20))) (.pt (spot x (towerTop + 1 / 20)))
      |>.faint |>.width (6 / 5)) ++
  [tag (spot ((towerLeft + towerRight) / 2) (towerTop + 1 / 5)) "floors" .center (ink quietRole)]

/-- The floors `-13, …, 13` as shelves, the object `shelves` of the tower. -/
def towerShelves : Elem Num :=
  shelfLines reach (intsFrom (-13) 27) .faint (6 / 5) |>.named "shelves"

/-- The object `n` of the tower is lowered so that the floors from `-to` to `to` stand where those
from `-13` to `13` stood. -/
def lowerTo (n : String) (to : Rat) : Clip Num := applyMatrix n 1 0 0 (num (reach / to))

/-- The frame of the films, about the circle and the tower. -/
def rollFrame : PILean.Scene.Frame :=
  { center := (3 / 4, 1 / 20), height := 37 / 10, aspect := 46 / 37 }

/-- The frame of the same size about the line that is rolled up. -/
def lineFrame : PILean.Scene.Frame := { rollFrame with center := (0, 1 / 20) }

end TDCSGFigures.Films.WallsLast

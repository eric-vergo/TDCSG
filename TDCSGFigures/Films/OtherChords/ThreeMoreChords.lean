/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Chord
import TDCSGFigures.Films.OtherChords.Common

/-!
# The film "Three more chords"

For the orders 8, 10 and 12, as for order 5, there is a radius with a chord that is cut into pieces;
a word carries each piece back onto the chord, and rolled up into a circle the chord makes one turn by
an irrational part of the circle. The words of order 8 are played letter by letter.

The points of order 8 are exact, and so is every turn by an eighth when it ends. The chords of the
orders 5, 10 and 12, the radii, and the places on the circles are rounded to less than `2⁻²⁰`. The
bending of the chord into a circle is an illustration between its two ends.

## Main definitions

* `Exchange`: what the film draws of an order; `five`, `eighths`, `tenths`, `twelfths`.
* `Loop`: a chord on its way from a straight line to a circle.
* `threeMoreChords`: the film.
-/

namespace TDCSGFigures.Films.OtherChords

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early TDCSGFigures.Examples

/-! ### The four chords -/

/-- What the film draws of an order. -/
structure Exchange where
  /-- The end of the chord where the parameter is `0`. -/
  first : Pt8
  /-- The other end. -/
  last : Pt8
  /-- The radius of the disks. -/
  radius : Rat
  /-- The cuts as parts of the chord, from `0` to `1`. -/
  cuts : List Rat
  /-- The turn of the rolled-up chord, as a part of the circle. -/
  turn : Rat
  /-- The marks of the point that the film follows, as parts of the circle. -/
  marks : List Rat

namespace Exchange

variable (x : Exchange)

/-- The number of pieces. -/
def count : Nat := x.cuts.length - 1

/-- The ends of the piece `i`, as parts of the chord. -/
def ends (i : Nat) : Rat × Rat := (x.cuts.getD i 0, x.cuts.getD (i + 1) 1)

/-- The point of the chord at the part `q`. -/
def point (q : Rat) : Pt8 := vadd x.first (vsmul (n8 q) (vsub x.last x.first))

end Exchange

/-- The part of a full turn that is left after the whole turns. -/
def fraction (q : Rat) : Rat := q - q.floor

/-- What the film draws of a `ChordExchange`. -/
def ChordExchange.drawn {d : Nat} [QSqrt.NonSquare d] (c : ChordExchange d) (k : Nat) : Exchange :=
  let point := fun (s : QSqrt d) => let p := c.point s; ((n8 (rough p.1), n8 (rough p.2)) : Pt8)
  { first := point (QSqrt.ofRat 0), last := point c.length, radius := rootNear c.radiusSq
    cuts := 0 :: c.pieces.map fun p => rough (p.1 / c.length)
    turn := rough (c.shift / c.length)
    marks := (c.marks (QSqrt.ofRat 0) k).map fun s => rough (s / c.length) }

/-- The number of marks on each circle. -/
def markCount : Nat := 48

/-- Order 8. The ends of its chord are exact. -/
def eighths : Exchange :=
  { eight.drawn markCount with
    first := eight.point (QSqrt.ofRat 0), last := eight.point eight.length }

/-- Order 12. -/
def twelfths : Exchange := twelve.drawn markCount

/-- The parameters of the cuts of the chord of order 10, from `-W` on: `0`, `√5 + 1 - φ`, `√5 + 1`,
`2√5`. -/
def tenCuts : List QSqrt5 := [rat 0, ⟨1 / 2, 1 / 2⟩, ⟨1, 1⟩, tenLength]

/-- A point of `ℤ[ζ₅]`, rounded. -/
def roughPoint (z : Zeta5) : Pt8 :=
  let p : Num × Num := z.toReal
  (n8 (p.1.near 32), n8 (p.2.near 32))

/-- Order 10. Its marks begin at the point `0`, the middle of the chord. -/
def tenths : Exchange where
  first := roughPoint (-pointW)
  last := roughPoint pointW
  radius := rootNear fourMinusPhi
  cuts := tenCuts.map fun s => rough (s / tenLength)
  turn := rough (tenShift / tenLength)
  marks := (tenMarks markCount).map fun s => rough (s / tenLength)

/-- Order 5, the chord of Chapter 2. -/
def fifths : Exchange where
  first := roughPoint (-chordEnd)
  last := roughPoint chordEnd
  radius := rootNear threePlusPhi
  cuts := 0 :: Chord.pieces.map fun (_, m, n) => rough ((Chord.goldenInt m n + rat 1) / rat 2)
  turn := rough (Chord.goldenInt (-1) 1)
  marks := []

/-! ### How a chord is drawn -/

/-- The color of the piece `i`: the colors of Chapter 2 for the pieces 1 and 2, which move forward, and
that of its piece 3 for all pieces that move back. -/
def pieceInk (i : Nat) : Ink := ink (pieceRole (min (i + 1) 3))

/-- The points to a unit of the picture: it is 390 points and 13/2 units wide. -/
def pointsToUnit : Rat := 60

/-- Short lines as one filled shape, `6/5` points wide. A stroked path with several lines would be
one shape for each line, and the page of the film is written faster with fewer shapes. -/
def shortLines (ls : List (Pt8 × Pt8)) (i : Ink) : Elem Num8 :=
  let half : Rat := 3 / 5 / pointsToUnit
  draw (Path.segs (ls.flatMap fun (a, b) =>
    let x := rough (b.1 - a.1)
    let y := rough (b.2 - a.2)
    let l := sqrtNear (x * x + y * y)
    let n : Pt8 := at_ (-y / l * half) (x / l * half)
    [.move (.pt (vadd a n)), .line (.pt (vadd b n)), .line (.pt (vsub b n)),
      .line (.pt (vsub a n)), .close])) |>.paint (.flat i true) |>.noStroke

/-- A stretch of a chord from `a` to `b` with a short bar at each end, across it, and `h` long to each
side. -/
def stretch (a b : Pt8) (i : Ink) (h : Rat := 7 / 100) : List (Elem Num8) :=
  let v := vsub b a
  let x := rough v.1
  let y := rough v.2
  let l := sqrtNear (x * x + y * y)
  let n : Pt8 := at_ (-y / l * h) (x / l * h)
  -- stroked, so that a bar keeps its width when the panel is enlarged
  let bar := fun (p : Pt8) =>
    Picture.segment (.pt (vsub p n)) (.pt (vadd p n)) |>.stroke i |>.width (6 / 5)
  [ Picture.segment (.pt a) (.pt b) |>.stroke i |>.width (7 / 2),
    bar a, bar b ]

/-- The piece `i` of the chord in the copy `m`. -/
def Exchange.piece (x : Exchange) (m : Scaled) (i : Nat) (h : Rat := 7 / 100) : Elem Num8 :=
  let (q, q') := x.ends i
  scope (stretch (m.at8 (x.point q)) (m.at8 (x.point q')) (pieceInk i) h)

/-- The two disks and the chord in its pieces, in the copy `m`. -/
def Exchange.panel (x : Exchange) (m : Scaled) (h : Rat := 7 / 100) : Elem Num8 :=
  scope (twoDisks m x.radius ++ (List.range x.count).map fun i => x.piece m i h)

/-! ### The chord rolled up -/

/-- A chord on its way from a straight line to a circle. It starts at `base` and goes up; at `roll = 1`
it is a circle to the right of `base`, clockwise from there. In between it is an arc of the length
`length`, of which every part keeps its share. A `roll` of `1/1000` looks straight. -/
structure Loop where
  /-- The place of the parameter `0`. -/
  base : Rat × Rat
  /-- The length of the chord in the picture. -/
  length : Rat
  /-- The part of a full turn that the chord makes. -/
  roll : Rat
  /-- How far the pieces have moved along it, as a part of it. -/
  moved : Rat := 0

namespace Loop

variable (o : Loop)

/-- The radius of the arc. -/
def radius : Rat := o.length / (twoPi * o.roll)

/-- The center of the arc. -/
def center : Rat × Rat := (o.base.1 + o.radius, o.base.2)

/-- The place at the part `q` of the chord, and `out` farther from the center. -/
def at8 (q : Rat) (out : Rat := 0) : Pt8 :=
  let u := unitNear (1 / 2 - o.roll * q)
  at_ (o.center.1 + (o.radius + out) * u.1) (o.center.2 + (o.radius + out) * u.2)

/-- The ends of a short bar across the chord at the part `q`. -/
def bar (q : Rat) (h : Rat) : Pt8 × Pt8 := (o.at8 q (-h), o.at8 q h)

/-- The path `p` along the chord by the part `t`, from the part `q` on, as a cubic curve. It is less
than a thousandth of the radius from the arc for a quarter turn, and has the same form at every
`roll`, so that the picture between two times is close to the arc too. -/
def curve (p : Path (Coord Num8)) (q t : Rat) : Path (Coord Num8) :=
  let v := unitNear (o.roll * t / 4)
  let k := 4 / 3 * v.2 / v.1 * o.radius
  let handle := fun (q e : Rat) =>
    let u := unitNear (1 / 2 - o.roll * q)
    vadd (o.at8 q) (at_ (e * k * u.2) (-(e * k * u.1)))
  p.cubicTo (.pt (handle q 1)) (.pt (handle (q + t) (-1))) (.pt (o.at8 (q + t)))

/-- The pieces with the numbers `is`, which lie one after the other, in the color of the first: a line
of two curves for each, and the bars at their ends. -/
def run (x : Exchange) (is : List Nat) (h : Rat := 7 / 100) : List (Elem Num8) :=
  let i₀ := is.headD 0
  let cuts := (x.ends i₀).1 :: is.map fun i => (x.ends i).2
  let line := is.foldl (init := Path.start (.pt (o.at8 ((x.ends i₀).1 + o.moved)))) fun p i =>
    let (q, q') := x.ends i
    let t := (q' - q) / 2
    o.curve (o.curve p (q + o.moved) t) (q + t + o.moved) t
  [ draw line |>.stroke (pieceInk i₀) |>.width (7 / 2),
    shortLines (cuts.map fun q => o.bar (q + o.moved) h) (pieceInk i₀) ]

/-- The number of the piece `i`, outside the loop. -/
def number (x : Exchange) (i : Nat) : Elem Num8 :=
  let (q, q') := x.ends i
  tag (o.at8 ((q + q') / 2 + o.moved) (19 / 100)) s!"{i + 1}" .center (pieceInk i)

/-- The piece `i` of the exchange on the loop. -/
def piece (x : Exchange) (i : Nat) (h : Rat := 7 / 100) : List (Elem Num8) :=
  let (q, q') := x.ends i
  let c : Pt8 := at_ o.center.1 o.center.2
  [ draw (Path.start (.pt (o.at8 (q + o.moved))) |>.arcBy (.pt c) (-(o.roll * (q' - q))))
      |>.stroke (pieceInk i) |>.width (7 / 2),
    shortLines [o.bar (q + o.moved) h, o.bar (q' + o.moved) h] (pieceInk i) ]

/-- All pieces on the loop. -/
def pieces (x : Exchange) : List (Elem Num8) := (List.range x.count).flatMap (o.piece x ·)

/-- The place where the ends of the chord meet: a short line inside the circle. -/
def seam : Elem Num8 :=
  Picture.segment (.pt (o.at8 0 (-1 / 4))) (.pt (o.at8 0 (-2 / 25))) |>.width (6 / 5)

end Loop

/-- The circle with the center `c` and the radius `r` as a loop. -/
def circleLoop (c : Rat × Rat) (r : Rat) : Loop :=
  { base := (c.1 - r, c.2), length := twoPi * r, roll := 1 }

/-! ### The places in the picture -/

/-- The two disks of order 8 in the middle of the picture. -/
def large : Scaled := ⟨(0, 9 / 20), 23 / 20⟩

/-- The place of the disks of order 5 in the first step. -/
def small5 : Scaled := ⟨(-121 / 100, 0), 29 / 50⟩

/-- The circle of order 5. -/
def loop5 : Loop := circleLoop (211 / 100, 0) (4 / 5)

/-- The horizontal places of the three columns. -/
def columns : List Rat := [-211 / 100, 0, 211 / 100]

/-- The disks of the three orders, in the middle of the picture (`low`) or above the circles. -/
def panelPlace (k : Nat) (low : Bool) : Scaled :=
  ⟨(columns.getD k 0, if low then 0 else 63 / 50), 37 / 100⟩

/-- The three orders. -/
def three : List Exchange := [eighths, tenths, twelfths]

/-- The circles of the three orders. -/
def loops : List Loop := columns.map fun x => circleLoop (x, -5 / 4) (4 / 5)

/-- The names of the three orders with their radii. -/
def threeWords : List (String × String) :=
  [("eighths", "$r \\approx 1.711$"), ("tenths", "$r \\approx 1.543$"),
    ("twelfths", "$r \\approx 1.377$")]

/-- The turns of the three circles, and their values. -/
def threeTurnWords : List (String × String) :=
  [("$2 - \\sqrt2$", "$\\approx 0.586$"), ("$(\\varphi - 1)/\\sqrt5$", "$\\approx 0.276$"),
    ("$\\sqrt3/3$", "$\\approx 0.577$")]

/-- The numbers of the pieces beside the chord in the copy `m`, `out` from it. -/
def Exchange.numbers (x : Exchange) (m : Scaled) (out : Pt8) : Elem Num8 :=
  scope ((List.range x.count).map fun i =>
    let (q, q') := x.ends i
    tag (vadd (m.at8 (x.point ((q + q') / 2))) out) s!"{i + 1}" .center (pieceInk i))

/-- The panel of the order number `k`: the name above and the radius below the disks. -/
def panelWords (k : Nat) (low : Bool) : List (Elem Num8) :=
  let m := panelPlace k low
  let (name, r) := threeWords.getD k ("", "")
  [ tag (at_ m.origin.1 (m.origin.2 + 9 / 10)) name .center,
    tag (at_ m.origin.1 (m.origin.2 - 4 / 5)) r .center (ink quietRole) ]

/-- How far to the right of the chord the pieces are put down. -/
def aside : Rat := 63 / 50

/-- The chord of order 8 as a straight line with `large`, moved to the right by `d`. -/
def largeLoop (d : Rat) : Loop :=
  { base := (rough (large.at8 eighths.first).1 + d, rough (large.at8 eighths.first).2)
    length := rough eight.length * large.scale, roll := 1 / 1000 }

/-- The two circles of order 8. -/
def bigLoops : List Loop := [circleLoop (-8 / 5, 0) (23 / 20), circleLoop (8 / 5, 0) (23 / 20)]

/-- A value on the way from `a` to `b`. -/
def between (t a b : Rat) : Rat := a + t * (b - a)

/-- The loop number `k` at the values `up`, for the way from the disks to the enlarged chord, and
`roll`. -/
def rolling (k : Nat) (up roll : Rat) : Loop :=
  let l₀ := largeLoop (k * aside)
  -- the enlarged chord
  let l₁ : Loop := { base := ([-59 / 20, 1 / 20].getD k 0, -19 / 10), length := 19 / 5, roll := 1 }
  let l₂ := bigLoops.getD k l₀
  { base := (between roll (between up l₀.base.1 l₁.base.1) l₂.base.1,
      between roll (between up l₀.base.2 l₁.base.2) l₂.base.2)
    -- the chord grows late, so that it stays in the picture
    length := between (roll * roll * roll) (between up l₀.length l₁.length) l₂.length
    roll := between roll (1 / 1000) 1 }

/-- The loop `o` with its pieces moved as the word of the piece `i` moves that piece: forward by the
turn for the pieces 1 and 2, and back by the rest of the circle for the others. -/
def turnedLoop (o : Loop) (x : Exchange) (i : Nat) : Loop :=
  { o with moved := if i < 2 then x.turn else x.turn - 1 }

/-- The numbers of the pieces on the loop, before the turn or after it. They are no part of what
turns: a number stays upright, so that it would go along an arc of its own, which the writer of the
page follows by hundreds of drawings. -/
def Loop.numbers (o : Loop) (x : Exchange) (after : Bool) : Elem Num8 :=
  scope ((List.range x.count).map fun i => (if after then turnedLoop o x i else o).number x i)

/-- Each circle `n` turns by one turn of `x` about `c` in `d` seconds. Its numbers `nNumbers` go
before, and come back as `nTurned` where the pieces are then. -/
def turnCircles (ns : List (String × Exchange × (Rat × Rat))) (d : Rat) : Clip Num8 :=
  seq [ allIn (3 / 10) (ns.map fun (n, _) => fadeOut s!"{n}Numbers"),
    allIn d (ns.map fun (n, x, c) => turnAbout n (at_ c.1 c.2) (-x.turn)),
    allIn (3 / 10) (ns.map fun (n, _) => fadeIn s!"{n}Turned") ]

/-- The point that jumps around a circle, in the look of `point`, but as disks of the picture, which
turn with it. -/
def jumper (p : Pt8) : Elem Num8 :=
  scope [ region (disk (.pt p) (n8 (17 / 2 / pointsToUnit))) (ink focusRole) (3 / 10) |>.noStroke,
    disk (.pt p) (n8 (9 / 2 / pointsToUnit)) |>.paint (.flat .ink true) |>.stroke .page |>.width 1 ]

/-! ### The film -/

/-- The frame of the film. -/
def threeFrame : Scene.Frame := { center := (0, 0), height := 5, aspect := 13 / 10 }

/-- The row of the letters. -/
def tapeRow : Rat × Rat := (0, -2)

/-- The distance of the letters of a word that is played slowly. -/
def slowGap : Rat := 12 / 25

/-- The word of the piece `i` in one line. -/
def wordLine (i : Nat) : Elem Num8 :=
  tag (at_ 0 (-2)) s!"${powersTex (eight.word i)}$" .center

/-- The number of the piece `i` at the place of its image, to the left of it. -/
def landedNumber (i : Nat) : Elem Num8 :=
  (turnedLoop (largeLoop aside) eighths i).number eighths i

/-- The letters of a word with the lengths of their powers. -/
def letterPowers : List Letter → List (Letter × Nat)
  | [] => []
  | l :: w =>
    let k := (w.takeWhile (· == l)).length
    (l, k + 1) :: letterPowers (w.drop k)
termination_by w => w.length
decreasing_by simp; omega

/-- The word `w` turns the object `n`, each power in one turn: `3/10` seconds for one letter, and
`1/10` more for each other. A turn of this length is long enough for the writer of the page to need
no drawings between those that it keeps. -/
def playPowers (m : Scaled) (n : String) (w : List Letter) : List (Clip Num8) :=
  (letterPowers w).map fun (l, k) =>
    let c := m.at8 (letterCenter l)
    let q : Turn := (k : Turn) * letterTurn l
    allIn ((k + 2 : Rat) / 10) [turnAbout (marksName l) c q, turnAbout n c q]

/-- The piece `i` of order 8 is taken from the chord, its word is played under its line of letters,
and it is put down to the right. -/
def carry (i : Nat) : List (Clip Num8) :=
  [ allIn (3 / 10) [appear s!"move{i}", fade s!"still{i}" (3 / 10), fadeIn s!"word{i}"] ] ++
    playPowers large s!"move{i}" (eight.word i) ++
  [ allIn (1 / 2) [slide s!"move{i}" (at_ aside 0), fadeOut s!"word{i}"],
    fadeIn s!"landed{i}" |>.during (1 / 5) ]

/-- The pieces that stay on the chord while piece 4 is carried. -/
def others : List Nat := [0, 1, 2, 4]

/-- The marks with the numbers `js` on all three circles. -/
def marksOf (js : List Nat) : Elem Num8 :=
  shortLines (js.flatMap fun j => (three.zip loops).map fun (x, o) =>
    o.bar (x.marks.getD j 0) (2 / 25)) (ink focusRole)

/-- The numbers of the marks in the groups in which they come: seven alone, then three by three. -/
def markGroups : List (List Nat) :=
  (List.range 7).map ([·]) ++ (List.range ((markCount - 5) / 3)).map fun n =>
    (List.range 3).map (3 * n + 7 + ·) |>.filter (· < markCount)

/-- The objects of the film that stand still or are moved by clips. -/
def threeStage : List (Elem Num8) :=
  [ scope [fifths.panel small5, fifths.numbers small5 (at_ (3 / 50) (-1 / 5))] |>.named "five",
    scope (loop5.pieces fifths) |>.named "fiveLoop",
    loop5.numbers fifths false |>.named "fiveLoopNumbers",
    loop5.numbers fifths true |>.named "fiveLoopTurned",
    loop5.seam |>.named "fiveSeam",
    tag (at_ (-121 / 100) (8 / 5)) "fifths" |>.named "fiveName",
    tag (at_ (-121 / 100) (-8 / 5)) "$r \\approx 2.149$" .center (ink quietRole) |>.named "fiveWord" ] ++
  (three.zipIdx.map fun (x, k) => x.panel (panelPlace k true) (1 / 25) |>.named s!"low{k}") ++
  ((List.range 3).map fun k => scope (panelWords k true) |>.named s!"lowWords{k}") ++
  turningDisks large eighths.radius ++
  ((List.range 5).flatMap fun i =>
    [ eighths.piece large i |>.named s!"still{i}", eighths.piece large i |>.named s!"move{i}",
      landedNumber i |>.named s!"landed{i}" ]) ++
  ([0, 1, 2, 4].map fun i => wordLine i |>.named s!"word{i}") ++
  [ tag (at_ (rough (large.at8 eighths.first).1 + aside) (-11 / 10)) "after" .center (ink quietRole)
      |>.named "aside",
    scope ((List.range 5).map ((largeLoop 0).number eighths)) |>.named "numbers",
    scope ((List.range 5).flatMap fun i =>
      [(rolling 0 1 0).number eighths i, (turnedLoop (rolling 1 1 0) eighths i).number eighths i])
      |>.named "chordNumbers",
    scope ((rolling 0 1 1).pieces eighths) |>.named "old",
    (rolling 0 1 1).numbers eighths false |>.named "oldNumbers",
    (rolling 0 1 1).numbers eighths true |>.named "oldTurned",
    scope ((List.range 5).flatMap fun i =>
      let o := turnedLoop (rolling 1 1 1) eighths i
      o.piece eighths i ++ [o.number eighths i]) |>.named "new",
    scope ((List.range 2).map fun k => (rolling k 1 1).seam) |>.named "seams" ] ++
  wordTape "letter" (eight.word 3) tapeRow slowGap ++
  [ tapeBar (eight.word 3) tapeRow slowGap |>.named "bar",
    tag (at_ (-8 / 5) 0) "$2 - \\sqrt2$" .south |>.named "turnWord",
    tag (at_ (-8 / 5) (-2 / 25)) "$\\approx 0.586$" .north (ink quietRole) |>.named "turnValue",
    tag (at_ (-8 / 5) (-9 / 5)) "before" .center (ink quietRole) |>.named "before",
    tag (at_ (-8 / 5) (-9 / 5)) "before, turned" .center (ink quietRole) |>.named "turned",
    tag (at_ (8 / 5) (-9 / 5)) "after" .center (ink quietRole) |>.named "after" ] ++
  ((List.range 3).flatMap fun k =>
    let x := three.getD k eighths
    let o := loops.getD k loop5
    let c : Pt8 := at_ o.center.1 o.center.2
    let (w, v) := threeTurnWords.getD k ("", "")
    [ x.panel (panelPlace k false) (1 / 25) |>.named s!"high{k}",
      scope (panelWords k false) |>.named s!"highWords{k}",
      disk (.pt c) (n8 o.radius) |>.stroke .faint |>.named s!"circle{k}",
      scope (o.pieces x) |>.named s!"loop{k}",
      o.numbers x false |>.named s!"loop{k}Numbers", o.numbers x true |>.named s!"loop{k}Turned",
      o.seam |>.named s!"seam{k}",
      scope [tag (vadd c (at_ 0 (3 / 100))) w .south,
        tag (vadd c (at_ 0 (-3 / 100))) v .north (ink quietRole)] |>.named s!"value{k}" ] ++
    [ jumper (o.at8 (x.marks.getD 0 0)) |>.named s!"jumper{k}" ])

/-- The two chords of order 8, on their way to the circles, and the first `marks` groups of marks.
Nothing is made while they are not shown, so that the writer of the page has less to draw. -/
def threeDerived : List ((String → Rat) → Elem Num8) :=
  [ fun v => if v "loops" == 0 then scope [] else showing (v "loops") ([[0], [1], [2, 3, 4]].flatMap fun is =>
      (rolling 0 (v "up") (v "roll")).run eighths is ++
        (turnedLoop (rolling 1 (v "up") (v "roll")) eighths (is.headD 0)).run eighths is),
    fun v => if v "marks" == 0 then scope [] else
      scope (markGroups.zipIdx.map fun (js, n) =>
        showing (max 0 (min 1 (v "marks" - n))) [marksOf js]) ]

/-- The names of the objects of the enlarged disks of order 8. -/
def largeNames : List String := ["diskA", "diskB", "turnA", "turnB"]

/-- **Three more chords.** -/
def threeMoreChords : Scene Num8 := withPoster (name := "all")
  { title := "Three more chords"
    description := "Two overlapping disks with a chord, for turns by an eighth, a tenth and a \
      twelfth. The chord of order 8 is cut into five pieces. Turn by turn, a word carries each \
      piece back onto the chord. Rolled up into a circle, the chord makes one turn by an irrational \
      part of the circle. The same holds for the two other orders, and the marks of a point that \
      jumps around the three circles never meet again."
    width := filmWidth
    frame := threeFrame
    trackers := [("loops", 0), ("up", 0), ("roll", 0), ("marks", 0)]
    stage := threeStage
    derived := threeDerived.map tracking
    play :=
      [ beat "fifths" "For fifths, we cut a chord into three pieces, and they moved like a circle \
            that turns."
          [ turnCircles [("fiveLoop", fifths, 211 / 100, 0)] 2 ],
        beat "three" "Eighths, tenths and twelfths have such a chord too, each at its own radius."
          ([ allIn showTime (["five", "fiveLoop", "fiveLoopTurned", "fiveSeam", "fiveName", "fiveWord"].map fadeOut) ] ++
            (List.range 3).map fun k =>
              allIn showTime [fadeIn s!"low{k}", fadeIn s!"lowWords{k}"]),
        beat "cut" "Take eighths. We cut the chord into five pieces."
          [ allIn showTime ([1, 2].map (fun k => fadeOut s!"low{k}") ++
              [0, 1, 2].map fun k => fadeOut s!"lowWords{k}"),
            (panelPlace 0 true).to large "low0" |>.during moveTime,
            allIn showTime ((largeNames ++ (List.range 5).map (s!"still{·}") ++ ["numbers"]).map
              fadeIn),
            vanish "low0" ],
        beat "word" "Twelve turns carry piece 4 back onto the chord, lower down. We put it beside \
            the chord."
          ([ allIn showTime ([appear "move3", fade "still3" (3 / 10), fadeIn "bar"] ++
              (List.range 12).map fun j => fadeIn s!"letter{j}") ] ++
            playWord large "move3" "bar" (eight.word 3) slowGap (3 / 5) ++
            -- the others are pale while the piece lies on the chord
            [ allIn (3 / 10) (others.map fun i => fade s!"still{i}" (1 / 5)), wait (6 / 5),
              allIn (3 / 5)
                (slide "move3" (at_ aside 0) :: others.map fun i => fade s!"still{i}" 1),
              allIn (3 / 10) ([fadeIn "landed3", fadeIn "aside", fadeOut "bar"] ++
                (List.range 12).map fun j => fadeOut s!"letter{j}") ]),
        beat "down" "Pieces 3 and 5 have words of their own, and move down by the same amount."
          (carry 2 ++ carry 4),
        beat "up" "Pieces 1 and 2 move up. Now the five fill the chord again, in a new order."
          (carry 0 ++ carry 1),
        beat "roll" "Join the ends of each chord, the old one and the new one: two circles."
          [ allIn (1 / 5) [set "loops" 1],
            allIn showTime ((largeNames ++ ["numbers", "aside"] ++ (List.range 5).flatMap fun i =>
              [s!"still{i}", s!"move{i}", s!"landed{i}"]).map fadeOut),
            allIn moveTime [set "up" 1], fadeIn "chordNumbers" |>.during (3 / 10), wait (3 / 5),
            fadeOut "chordNumbers" |>.during (3 / 10), allIn (5 / 2) [set "roll" 1],
            allIn (2 / 5) (["old", "oldNumbers", "new", "seams", "before", "after"].map fadeIn),
            allIn (1 / 5) [set "loops" 0] ],
        beat "turn" "The five words together are one turn, by $2 - \\sqrt2$ of the circle."
          [ allIn (3 / 10) [fadeIn "turnWord", fadeIn "turnValue"],
            fadeOut "before", turnCircles [("old", eighths, -8 / 5, 0)] (5 / 2), fadeIn "turned" ],
        beat "all" "Tenths take three words and twelfths four. Each time they turn the rolled-up \
            chord once, by the part shown."
          [ allIn showTime (["old", "oldTurned", "new", "seams", "turnWord", "turnValue", "turned",
              "after"].map fadeOut),
            allIn showTime ((List.range 3).flatMap fun k =>
              [s!"high{k}", s!"highWords{k}", s!"loop{k}", s!"loop{k}Numbers",
                s!"seam{k}"].map fadeIn),
            wait 1,
            turnCircles ((List.range 3).map fun k =>
              (s!"loop{k}", three.getD k eighths, columns.getD k 0, -5 / 4)) (5 / 2),
            allIn showTime ((List.range 3).map fun k => fadeIn s!"value{k}") ],
        beat "marks" "Each of these parts is irrational. A point that jumps on and on never meets one \
            of its marks again."
          ([ allIn showTime ((List.range 3).flatMap fun k =>
              [fadeOut s!"loop{k}", fadeOut s!"loop{k}Turned", fadeOut s!"seam{k}",
                fadeIn s!"circle{k}", fadeIn s!"jumper{k}"]) ] ++
            -- the mark of a place comes when the point has left it
            (List.range 6).map (fun (j : Nat) =>
              seq [together [allIn (7 / 10) ((List.range 3).map fun k =>
                    turnAbout s!"jumper{k}" (at_ (columns.getD k 0) (-5 / 4))
                      (-(three.getD k eighths).turn)),
                  seq [wait (3 / 10), allIn (3 / 10) [set "marks" ((j : Rat) + 1)]]],
                wait (1 / 10)]) ++
            [ allIn (3 / 10) (set "marks" 7 :: (List.range 3).map fun k => fadeOut s!"jumper{k}"),
              seq ((List.range (markGroups.length - 7)).map fun (n : Nat) =>
                allIn (3 / 10) [set "marks" ((n : Rat) + 8)]) ]) ] }

end TDCSGFigures.Films.OtherChords

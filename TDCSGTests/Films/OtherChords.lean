/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.OtherChords
import TDCSGTests.Films.Steps

/-!
# The films of the chapter "Infinite orbits": their steps, and what they draw

The places that the films draw are compared with the facts they show. The turns and the slides are
read from the play of the film and applied to the ends of a piece in exact numbers. A line marked
"altered" changes one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.OtherChords

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures TDCSGFigures.Films TDCSGFigures.Films.OtherChords
open TDCSGFigures.Early TDCSGFigures.Examples

/-! ### The steps -/

#guard filmErrors OtherChords.films == []
#guard threeMoreChords.pauses.map (·.1) ==
  ["fifths", "three", "cut", "word", "down", "up", "roll", "turn", "all", "marks"]
#guard smallerCopies.pauses.map (·.1) == ["first", "second", "more", "zoom", "again", "last"]
-- Altered: a still that is no step.
#guard stepErrors (withPoster smallerCopies "nowhere") == ["no still"]

/-! ### Rounded numbers -/

/-- Whether two numbers differ by less than `2⁻²⁰`. -/
def close (x y : Num8) : Bool :=
  QSqrt.lt (x - y) (n8 (1 / 2 ^ 20)) && QSqrt.lt (y - x) (n8 (1 / 2 ^ 20))

/-- Whether two points have close coordinates. -/
def closePt (p q : Pt8) : Bool := close p.1 q.1 && close p.2 q.2

/-- Whether `unitNear` is close to the exact unit vectors at the eighths of a turn, each at the part
`e` later. -/
def unitsFit (e : Rat) : Bool :=
  (List.range 17).all fun k =>
    let q : Rat := (k : Rat) / 8 - 1
    let u := unitNear (q + e)
    closePt (n8 u.1, n8 u.2) ((Scalar.unit? q).getD (at_ 9 9))

#guard unitsFit 0
-- Altered: a millionth of a turn is seen.
#guard !unitsFit (1 / 10 ^ 6)

/-! ### Every turn of a word, as the film plays it -/

/-- The points `ps` of the object `n` after all turns and slides of the play up to the time `t`, and
whether a turn was one that the field holds. -/
def carried (s : Scene Num8) (n : String) (t : Rat) (ps : List Pt8) : Option (List Pt8) :=
  ((Clip.seq s.play).cues 0).foldlM (init := ps) fun ps c =>
    if t < c.start + c.clip.dur then some ps else
    match c.clip with
    | .act m (.turn q (some o)) .. =>
      if m == n then (Scalar.unit? q : Option Pt8).map fun u =>
        ps.map fun p => vadd o (cmul8 (vsub p o) u) else some ps
    | .act m (.slide v) .. => if m == n then some (ps.map (vadd v)) else some ps
    | _ => some ps
where
  /-- The product of two points as complex numbers. -/
  cmul8 (z w : Pt8) : Pt8 := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The end of a scene. -/
def ending {K : Type} (s : Scene K) : Rat := s.dur

/-- The ends of the piece `i` of order 8 in the large picture, moved along the chord by `s`. -/
def pieceEnds (i : Nat) (s : QSqrt 2) : List Pt8 :=
  let (q, q') := eight.ends i
  [large.at8 (eight.point (q + s)), large.at8 (eight.point (q' + s))]

/-- Whether the film carries the piece `i` to the chord moved by `s`, and puts it down beside it. -/
def lands (i : Nat) (s : QSqrt 2) : Bool :=
  carried threeMoreChords s!"move{i}" (ending threeMoreChords) (pieceEnds i (n8 0)) ==
    some ((pieceEnds i s).map (vadd (at_ aside 0)))

#guard (List.range 5).all fun i => lands i (eight.shiftOf i)
-- Altered: the piece 3 does not land where the pieces 1 and 2 do.
#guard !lands 2 (eight.shiftOf 0)

/-- How long the object `n` lies still before its last slide. -/
def restBeforeSlide (s : Scene Num8) (n : String) : Rat :=
  let moves := ((Clip.seq s.play).cues 0).filterMap fun c => match c.clip with
    | .act m (.turn ..) .. | .act m (.slide _) .. =>
      if m == n then some (c.start, c.start + c.clip.dur) else none
    | _ => none
  match moves.reverse with
  | (t, _) :: (_, t') :: _ => t - t'
  | _ => 0

-- Piece 4 lies on the chord for more than a second before it is put aside. Altered: piece 3, in
-- the fast words, does not.
#guard restBeforeSlide threeMoreChords "move3" ≥ 1
#guard !(restBeforeSlide threeMoreChords "move2" ≥ 1)

/-- The times at which the point of the first circle begins to jump, and those at which a mark
begins to come. -/
def jumpsAndMarks (s : Scene Num8) : List Rat × List Rat :=
  let cs := (Clip.seq s.play).cues 0
  (cs.filterMap fun c => match c.clip with
      | .act "jumper0" (.turn ..) .. => some c.start
      | _ => none,
    cs.filterMap fun c => match c.clip with
      | .set "marks" .. => some c.start
      | _ => none)

/-- Whether each jump begins before the mark of the place that it leaves comes. -/
def marksFollow (s : Scene Num8) : Bool :=
  let (js, ms) := jumpsAndMarks s
  js.length == 6 && (js.zip ms).all fun (j, m) => decide (j < m)

#guard marksFollow threeMoreChords
-- Altered: with the marks one jump earlier.
#guard !(let (js, ms) := jumpsAndMarks threeMoreChords
  ((js.drop 1).zip ms).all fun (j, m) => decide (j < m))

-- The new order: a piece begins where another ends, from the end of the chord to the other end.
#guard ([2, 3, 4, 0, 1].map fun i => (eight.ends i).1 + eight.shiftOf i) ==
  [n8 0, (eight.ends 2).2 + eight.shiftOf 2, (eight.ends 3).2 + eight.shiftOf 3,
    (eight.ends 4).2 + eight.shiftOf 4, (eight.ends 0).2 + eight.shiftOf 0]

-- The words in the picture are those that are played, also with their powers in one line.
#guard powersTex (eight.word 3) == "abab^{-1}a^{-1}ba^{-1}b^{-2}a^{-1}ba"
#guard powersTex longWord ==
  "b^{2}a^{2}babab^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}a^{-1}b^{-2}a^{-1}b^{-1}"
#guard (List.range 5).all fun i =>
  (letterPowers (eight.word i)).flatMap (fun (l, k) => List.replicate k l) == eight.word i
#guard (List.range 5).map (fun i => (eight.word i).length) == [24, 24, 18, 12, 16]

/-! ### The chords and the circles -/

/-- Whether the exchange `x` is what its circle shows: with the turn `τ`, the pieces 1 and 2 move
forward by it and end at the end, and the others move back and begin at the beginning. -/
def isOneTurn (x : Exchange) (τ : Rat) : Bool :=
  close (n8 (x.cuts.getD 2 0 + τ)) (n8 1) && x.cuts.head? == some 0 &&
    close (n8 (x.cuts.getLast?.getD 0)) (n8 1) &&
    (x.cuts.zip x.cuts.tail).all fun (q, q') => decide (q < q')

#guard isOneTurn fifths fifths.turn && three.all fun x => isOneTurn x x.turn
-- Altered: the turn of another order.
#guard !isOneTurn tenths twelfths.turn
#guard (fifths :: three).map Exchange.count == [3, 5, 3, 4]

-- The chords of the orders 8, 10 and 12 begin on a rim, that of order 5 on the rim of the right disk.
/-- Whether `p` is on the circle of the radius `r` about `c`. -/
def onRim (r c : Rat) (p : Pt8) : Bool :=
  close (vnormSq (vsub p (at_ c 0))) (n8 (r * r))

#guard onRim eighths.radius (-1) eighths.first && onRim twelfths.radius (-1) twelfths.first &&
  onRim tenths.radius 1 tenths.first && onRim tenths.radius (-1) tenths.last &&
  onRim fifths.radius 1 fifths.first && onRim fifths.radius (-1) fifths.last
-- Altered: a radius that is a thousandth smaller.
#guard !onRim (eighths.radius - 1 / 1000) (-1) eighths.first

-- The cuts of the chord of order 10 are the ends of its pieces.
#guard tenPieces.zipIdx.all fun ((_, (p, q), _), i) =>
  let (s, s') := tenths.ends i
  closePt (tenths.point s) (roughPoint p) && closePt (tenths.point s') (roughPoint q)

-- The numbers in the picture.
#guard three.map (fun x => (x.radius * 1000 + 1 / 2).floor) == [1711, 1543, 1377]
#guard (fifths.radius * 1000 + 1 / 2).floor == 2149
#guard three.map (fun x => (x.turn * 1000 + 1 / 2).floor) == [586, 276, 577]

/-- Whether the marks are different, and each is one turn by `τ` after the one before. -/
def marksFit (x : Exchange) (τ : Rat) : Bool :=
  x.marks.length == markCount && allDistinct x.marks &&
    (x.marks.zip x.marks.tail).all fun (q, q') =>
      let d := fraction (q + τ - q' + 1 / 2) - 1 / 2
      decide (-1 / 2 ^ 18 < d ∧ d < 1 / 2 ^ 18)

#guard three.all fun x => marksFit x x.turn
-- The lines that are drawn as filled shapes have the width of a stroke of the film.
#guard pointsToUnit * threeMoreChords.frame.height * threeMoreChords.frame.aspect == filmWidth
-- Every mark is drawn in a group, and the film shows all groups. Altered: one group is left out.
#guard markGroups.flatten == List.range markCount
#guard (markGroups.drop 1).flatten != List.range markCount
#guard (((Clip.seq threeMoreChords.play).cues 0).filterMap fun c => match c.clip with
  | .set "marks" v .. => some v
  | _ => none) == (List.range markGroups.length).map fun (n : Nat) => (n : Rat) + 1
-- Altered: a turn by three fifths, which comes back after five jumps.
#guard three.all fun x => !marksFit x (3 / 5)
#guard !marksFit { eighths with marks := (List.range markCount).map fun (k : Nat) => fraction (3 * (k : Rat) / 5) }
  (3 / 5)

-- The loop at rest is the straight chord, and rolled up it is the circle: the ends meet.
#guard (List.range 6).all fun k =>
  let q := eighths.cuts.getD k 0
  let p := (largeLoop 0).at8 q
  let p' := large.at8 (eighths.point q)
  QSqrt.lt (vnormSq (vsub p p')) (n8 (1 / 10 ^ 4))
#guard bigLoops.all fun o => closePt (o.at8 0) (o.at8 1)
#guard !closePt ((rolling 0 1 (1 / 2)).at8 0) ((rolling 0 1 (1 / 2)).at8 1)

/-- Whether the curve along the part `t` of a circle of the radius `1` ends on it, and is less than
`10⁻⁴` from it at its parameter `1/4`, near which it is farthest away. -/
def curveFits (t : Rat) : Bool :=
  let o := circleLoop (0, 0) 1
  match o.curve (.start (.pt (o.at8 0))) 0 t with
  | .segs [.move (.pt a), .cubic (.pt b) (.pt c) (.pt d)] _ =>
    let p := vsmul (n8 (1 / 64)) (vadd (vadd (vsmul (n8 27) a) (vsmul (n8 27) b))
      (vadd (vsmul (n8 9) c) d))
    let miss := vnormSq p - n8 1
    closePt d (o.at8 t) && QSqrt.lt miss (n8 (1 / 5000)) && QSqrt.lt (n8 (-1 / 5000)) miss
  | _ => false

-- The rolled chord is drawn on its circle: a piece is two curves, each at most a sixth of the
-- circle. Altered: one curve for a third of the circle.
#guard curveFits (1 / 6) && curveFits (1 / 100) && !curveFits (1 / 3)
#guard (List.range 5).all fun i =>
  let (q, q') := eighths.ends i
  decide ((q' - q) / 2 ≤ 1 / 6)

-- The first circle, turned, shows each piece where the second one shows it.
#guard (List.range 5).all fun i =>
  let (q, _) := eighths.ends i
  let (o, o') := ({ rolling 0 1 1 with moved := eighths.turn }, turnedLoop (rolling 1 1 1) eighths i)
  closePt (vadd (o.at8 (q + o.moved)) (at_ (16 / 5) 0)) (o'.at8 (q + o'.moved))
-- Altered: without the turn it does not.
#guard !(closePt (vadd ((rolling 0 1 1).at8 0) (at_ (16 / 5) 0))
  ((rolling 1 1 1).at8 eighths.turn))

/-! ### Smaller and smaller copies -/

/-- Where the film carries the object `n` from `p*`. -/
def arrives (n : String) (k : Nat) : Bool :=
  carried smallerCopies n (ending smallerCopies) [plain.at8 tip] == some [plain.at8 (copy k)]

#guard arrives "walker" 0 && arrives "runner" 1
-- Altered: neither arrives at the next point.
#guard !arrives "walker" 1 && !arrives "runner" 2

/-- Whether every letter of the word finds the point in its own disk. -/
def staysInDisks (w : List Letter) (r2 : QSqrt 2) : Bool :=
  (w.zip (eight.path w tip)).all fun (l, p) =>
    QSqrt.le (distSq p (ChordExchange.centre l)) r2

#guard staysInDisks fourLetters eight.radiusSq && staysInDisks longWord eight.radiusSq
-- Altered: in smaller disks a letter of the long word misses.
#guard !staysInDisks longWord (n8 (3 / 2 * (3 / 2)))

-- Whenever the enlargement rests, a point is where the one before it was; the rest of the time not.
#guard (List.range 6).all fun n => (List.range 6).all fun k =>
  shownHeight (n + k) n == shownHeight k 0
#guard !(shownHeight 1 (1 / 2) == shownHeight 0 0)
-- The box shows the point `q k` at the heights `4 (√2 - 1)^k`, and is `√2 + 1` larger each time.
#guard shownHeight 0 0 == n8 4 && shownHeight 1 0 == ⟨-4, 4⟩ && zoomScale 1 == zoomScale 0 * ⟨1, 1⟩
-- During an enlargement all heights grow by the same factor.
#guard [1 / 4, 1 / 2, 3 / 4].all fun (t : Rat) => (List.range 5).all fun k =>
  shownHeight k (2 + t) * shownHeight 0 0 == shownHeight 0 (2 + t) * shownHeight k 0
#guard (List.range 7).map growthWords == ["2.4", "5.8", "14", "34", "82", "198", "478"].map
  fun g => s!"enlarged ${g}\\times$"

/-- The numbers of the marks of the left rim that are partly inside the box at the value `0`: some
of nine points of the mark is. -/
def marksInBox : List Nat :=
  let (lo, hi) := boxCorners
  (List.range 8).filter fun k => (List.range 9).any fun j =>
    let (a, b) := markEnds k
    let p := boxImage 0 (vadd a (vsmul (n8 ((j : Rat) / 8)) (vsub b a)))
    QSqrt.lt (n8 lo.1) p.1 && QSqrt.lt p.1 (n8 hi.1) && QSqrt.lt (n8 lo.2) p.2 &&
      QSqrt.lt p.2 (n8 hi.2)

-- The box shows every mark of the rim that lies in the small frame. Altered: only one of them.
#guard marksInBox == boxMarks
#guard marksInBox != boxMarks.drop 1
-- A mark ends on the rim, and the box puts the points where their own objects are.
#guard boxMarks.all fun k => onRim radius8 (-1) (markEnds k).2
#guard (List.range 5).all fun k =>
  boxImage 2 (copy k) == boxPlace (shownHeight k 2)

/-- The height of the point `q k` in the box at the time `t`, as the film moves it. -/
def boxHeight (k : Nat) (t : Rat) : Option Num8 :=
  (carried smallerCopies s!"point{k}" t [(n8 0, shownHeight k 0)]).bind fun ps => ps.head?.map (·.2)

-- At the end every point that is left has the height of the box's scale. Altered: another scale.
#guard ((List.range followedPoints).drop 6).all fun k =>
  boxHeight k (ending smallerCopies) == some (shownHeight k 6)
#guard !(boxHeight 7 (ending smallerCopies) == some (shownHeight 7 5))

-- There are enough points: the last one is less than two pixels from `p*` at the last enlargement.
#guard QSqrt.lt (shownHeight (followedPoints - 1) 6) (n8 (1 / 30))
-- `p*` is on the rim of the left disk.
#guard onRim radius8 (-1) tip

end TDCSGTests.Films.OtherChords

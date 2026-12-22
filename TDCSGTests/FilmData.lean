/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures
import TDCSGCompute.Orbit
import TDCSGCompute.Spec
import Lean.Elab.Command
import Std.Data.HashSet

/-!
# The data of the films against independent computations, and altered data that must fail

`TDCSGFigures.Data.Films.*` finds places of a point from the labels of the center graph. Here the
two generators find them: the lists are closed under the generators (`isClosed`), and the orbit
engine counts the same numbers. The pictures of the orders 8 and 12 are recomputed with the engine's
arithmetic. Each `_altered` theorem changes one thing in the data, a letter, a step, a radius or a
floor, and proves by `decide +kernel` that the check of the films then fails.
-/

namespace TDCSGTests.FilmData

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-! ### Orbits -/

/-- Whether the list contains `0` and with each of its points the images under `a`, `b` and their
inverses. -/
def isClosed (r2 : QSqrt5) (zs : List Zeta5) : Bool :=
  let keys := Std.HashSet.ofList (zs.map pointKey)
  keys.contains (pointKey origin) && zs.all keyFits && zs.all fun z =>
    [Letter.a, .aInv, .b, .bInv].all fun l => keys.contains (pointKey (l.act r2 z))

#guard Front.keys.all fun (r, k) =>
  (Front.places r).length == k && isClosed (rat (r * r)) (Front.places r)

-- The places at one radius are not closed under the turns at the next.
#guard (Front.keys.zip Front.keys.tail).all fun ((r, _), (r', _)) =>
  !isClosed (rat (r' * r')) (Front.places r)

-- The orbit engine finds the same numbers of places.
run_cmd do
  let F := TDCSGCompute.CycField.make 5
  for (r, k) in [("9/4", 9), ("1521/400", 71), ("1681/400", 151), ("441/100", 801)] do
    match TDCSGCompute.parseRadiusSq F (some r) none with
    | .error e => throwError e
    | .ok r2 =>
      let res ← (TDCSGCompute.orbit (TDCSGCompute.DiskTest.make F r2) F.zero
        { cap := 5000, conj := false } : IO _)
      unless res.complete && res.size == k do throwError "{r}: {res.size} places"

-- The places of the two points `z = 0.86` and `z = -0.6`, closed under the generators, with the
-- coordinates multiplied by the denominator.
#guard
  let closed := fun (den : Int) (zs : List Zeta5) =>
    let keys := Std.HashSet.ofList (zs.map pointKey)
    zs.all fun z => [Letter.a, .aInv, .b, .bInv].all fun l =>
      let o := Zeta5.ofInt den * l.centre
      let y := if QSqrt.le (z - o).normSq (radiusSq * rat (den * den)) then o + (z - o) * l.turn
        else z
      keys.contains (pointKey y)
  closed 100 (TwoDisks.shortPlaces.map (·.num)) &&
    closed 5 (longLabels.flatMap Box.longPlacesOf)

/-! ### Clusters -/

-- The points of a cluster are `±2 (x - P(n))` for the labels `n` of the component of `0`.
#guard [39 / 20, 41 / 20, 21 / 10].all fun r : Rat =>
  let fromLabels := Std.HashSet.ofList ((Front.labels r).map fun n =>
    let y := Zeta5.ofInt 1 - Zeta5.ofInt 2 * proj n
    pointKey (if weight n == 0 then y else -y))
  let cluster := Std.HashSet.ofList ((Survey.clusterBelow r).flatten.map pointKey)
  fromLabels.size == cluster.size && fromLabels.all cluster.contains

-- `partners` gives the points `2 ζʲ - y`, and the disk test in integers is the exact one.
#guard (Survey.clusterBelow (21 / 10)).flatten.all fun y =>
  Survey.partners y == (List.range 5).map fun j => Zeta5.ofInt 2 * zeta j - y

#guard Survey.clusterCritical.flatten.all fun y => (Survey.partners y).all fun w =>
  normLe 1 7 1 w == QSqrt.le w.normSq threePlusPhi

/-! ### The word played again and again -/

-- The rounds are those of the letters as permutations of the plane, on both ends of the segment and
-- on its midpoint, and `onChord` is the test with the division by `E`.
#guard
  let act := fun (l : Letter) (z : Zeta5) =>
    let o := Zeta5.ofInt 100 * l.centre
    if QSqrt.le (z - o).normSq (threePlusPhi * rat 10000) then o + (z - o) * l.turn else z
  let round := fun z => Survey.turnWord.foldl (fun z l => act l z) z
  let two := Zeta5.ofInt 2
  let (p, q) := Survey.segment
  let paths := [two * p, two * q, p + q].map fun z =>
    (List.range 116).scanl (fun z _ => round z) z
  let rs := Survey.rounds 116 Survey.segment
  paths == [rs.map (two * ·.1), rs.map (two * ·.2), rs.map fun (p, q) => p + q] &&
    rs.all fun (p, q) => [p, q].all fun z =>
      let w := z * chordEnd.conj
      Survey.onChord z == (w == w.conj && QSqrt.le z.normSq (chordEnd.normSq * rat 2500))

/-! ### The orders 8 and 12 with the engine's arithmetic -/

/-- Whether the engine, with its own disk test, moves the two points along the word, every letter
turning both, to the two given points. -/
def engineCarries (F : TDCSGCompute.CycField) (r2 : TDCSGCompute.RadiusSq) (w : List Letter)
    (p q p' q' : TDCSGCompute.Elem) : Bool :=
  engineWord F r2 w p == some (true, p') && engineWord F r2 w q == some (true, q')

/-- Whether the engine confirms every word of the exchange, on both ends of its piece. The chord
starts at `start` in the direction `dir`, and `root` is `√d`; the parameters are integers of
`ℤ[√d]`. -/
def engineExchange {d : Nat} [QSqrt.NonSquare d] (c : OtherChords.ChordExchange d)
    (F : TDCSGCompute.CycField) (r2 : TDCSGCompute.RadiusSq)
    (root start dir : TDCSGCompute.Elem) : Bool :=
  let point := fun (s : QSqrt d) =>
    F.add start (F.mul dir (F.add (F.ofInt s.a.num) (F.smul s.b.num root)))
  (List.range c.pieces.length).all fun i =>
    let (s, t) := c.ends i
    let e := c.shiftOf i
    [s, t, e].all (fun u => u.a.den == 1 && u.b.den == 1) &&
      engineCarries F r2 (c.word i) (point s) (point t) (point (s + e)) (point (t + e))

-- The five words of order 8, on the vertical chord from the critical point.
#guard OtherChords.eight.pieces.length == 5 &&
  engineExchange OtherChords.eight field8 r2Eight sqrt2 pStar8.c field8.pows[2]!

-- The four words of order 12, on the chord from the critical point.
#guard OtherChords.twelve.pieces.length == 4 &&
  engineExchange OtherChords.twelve field12 r2Twelve sqrt3 pStar12.c chordDir12

-- The walk of order 8: the engine decides for the end of each of the eight steps from each vertex
-- whether it lies in the disk of radius `0.85`, as the exact test of the film does. The positions
-- are multiplied by `1000`.
#guard OtherWalls.walk.length == 64 && OtherWalls.walk.all fun v => (List.range 8).all fun j =>
  let w := v.step j
  let z := field8.add (field8.smul 849 field8.pows[2]!) (field8.smul 1000 w.c.toArray)
  match field8.signReal (field8.sub (field8.ofInt (850 * 850)) (field8.normSq z)) with
  | some t => w.inDisk == decide (0 ≤ t)
  | none => false

/-! ### The map of critical radii -/

-- The numerical values lie on or above the curve `g`, up to the rounding of the table to six
-- places, and those of the orders up to `32` lie above it by more than that. Floating point.
#guard Survey.numericalRadii.all fun (n, m) =>
  let gap := m.toFloat / 1000000 - Survey.curve n.toFloat
  gap > -0.0000006 && (n > 32 || gap > 0.0000006)

/-! ### Altered data -/

/-- With its first letter changed, the first word of order 8 does not carry its piece. -/
theorem eight_altered :
    ({ OtherChords.eight with pieces := match OtherChords.eight.pieces with
      | (t, b, _ :: w) :: l => (t, b, .a :: w) :: l
      | l => l } : OtherChords.ChordExchange 2).pieceMoves 0 = false := by
  decide +kernel

/-- At a slightly smaller radius not every letter of the first word of order 8 acts. -/
theorem eight_smaller :
    ({ OtherChords.eight with radiusSq := ⟨10 - 1 / 1000, -5⟩ } :
      OtherChords.ChordExchange 2).pieceMoves 0 = false := by
  decide +kernel

/-- At a slightly smaller radius not every letter of the first word of order 12 acts. -/
theorem twelve_smaller :
    ({ OtherChords.twelve with radiusSq := ⟨40 - 1 / 1000, -22⟩ } :
      OtherChords.ChordExchange 3).pieceMoves 0 = false := by
  decide +kernel

/-- Without its last step the walk of the box ends on the floor `27`, short of the wall's far side.
-/
theorem box_shorter : Box.boxFloors.dropLast.getLast? = some 27 := by
  decide +kernel

/-- At the radius `2.13` the walk of the box leaves the window. -/
theorem box_smaller : Box.boxWalk.all (windowTest 45369 10000 1 2) = false := by
  decide +kernel

/-- Without the marks the counter `h` moves along the slanted step into the cap. -/
theorem cap_unmarked :
    OtherWalls.edges.all (fun (v, w) =>
      if OtherWalls.mark v != 0 || OtherWalls.mark w != 0 then v.h == w.h else true) = false := by
  decide +kernel

/-- Floor `1` is no wall for the counter `n₀` of the long walk. -/
theorem floor_one : isGoodLevel radiusSq longX 0 1 = some false := by
  decide +kernel

/-- With `b` instead of `b⁻¹` the segment is cut by a rim, or does not come back to the chord as
listed: the ninth round does not carry it along the chord. -/
theorem rounds_altered :
    ((List.replicate 9 [Letter.a, .b]).flatten.foldlM (fun s l => Survey.segmentStep l s)
      Survey.segment).any (fun s => Survey.onChord s.1 && Survey.onChord s.2) = false := by
  decide +kernel

/-- The word `(a b)¹²` does not fill the table of the two separate disks. -/
theorem product_altered :
    allDistinct (((List.replicate 12 [Letter.a, .b]).flatten.scanl (fun (x, y) l =>
      (Appendix.turnPoint l x, Appendix.turnPoint l y)) (leftSample, rightSample))) = false := by
  decide +kernel

end TDCSGTests.FilmData

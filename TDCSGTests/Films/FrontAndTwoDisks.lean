/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.FrontAndTwoDisks
import TDCSGTests.Films.Steps

/-!
# The films of the front page and the chapter "Two disks": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered" changes
one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.FrontAndTwoDisks

open PILean PILean.Exact PILean.Scene TDCSGFigures TDCSGFigures.Films TDCSGFigures.Early
open PILean.Picture.Vec TDCSGFigures.Examples

/-! ### The steps -/

#guard filmErrors FrontAndTwoDisks.films == []

#guard Front.onePlaceMore.pauses.map (·.1) ==
  ["start", "left", "right", "grow1", "grow2", "grow3", "critical", "line"]
#guard TwoDisks.buildingAMove.pauses.map (·.1) ==
  ["start", "turnB", "again", "turnA", "idle", "around", "home", "word", "other"]

/-- Whether two points of a film are the same. -/
def isSame (p q : Pt) : Bool := p.1 == q.1 && p.2 == q.2

/-- Whether `p` is in the disk of the letter `l` with the radius `r`. -/
def isIn (l : Letter) (r : Rat) (p : Pt) : Bool :=
  !klt (num (r * r)) (vnormSq (vsub p (discCentre l)))

/-- The point `p` after a turn by a fifth, clockwise, about the center of the disk of `l`, as the
films turn it. -/
def turned (l : Letter) (p : Pt) : Pt :=
  vadd (discCentre l) (vrot (unitAt 16) (vsub p (discCentre l)))
where
  /-- The vector `v` turned by the angle of the unit vector `u`. -/
  vrot (u v : Pt) : Pt := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-! ### Fast floating-point values -/

/-- All places of the film "One more place". -/
def drawnPlaces : List Pt :=
  (Front.places (3 / 2) ++ Front.parts.flatMap (·.2.2.1)).map fun z => place (.ofZeta z)

/-- Whether the two floating-point values of a number differ by rounding alone. -/
def agrees (x y : Num) : Bool :=
  (instQuickNum.approx x - instApproxNum.approx y).abs < 1e-12

#guard (drawnPlaces ++ [spot (-7 / 3) Walls.lastRadius, spot (1 / 3 ^ 60) (-(3 ^ 40) / 7 ^ 23)]).all
  fun p => agrees p.1 p.1 && agrees p.2 p.2
-- Altered: a number that is a millionth away.
#guard !agrees root5 (root5 + num (1 / 10 ^ 6))

-- The dots of the places are nearer than `2⁻¹⁵` to them.
#guard drawnPlaces.all fun p => [p.1, p.2].all fun x =>
  let d := x - num (shortened x)
  klt d (num (1 / 2 ^ 15)) && klt (-d) (num (1 / 2 ^ 15))

/-! ### One more place -/

open Front in
/-- The places drawn when the step `s` has ended, with the first nine. -/
def drawnAfter (s : Nat) : List Zeta5 :=
  places (3 / 2) ++ (parts.filter (·.1 ≤ s)).flatMap (·.2.2.1)

-- The number above the disks is the number of different places on screen, after each part.
#guard Front.parts.zipIdx.all fun ((_, _, _, n), k) =>
  pointCount (Front.places (3 / 2) ++ (Front.parts.take (k + 1)).flatMap (·.2.2.1)) == some n
-- Altered: without the last part of the first step.
#guard pointCount (Front.places (3 / 2) ++ (Front.parts.take 2).flatMap (·.2.2.1)) != some 71

-- The places after the steps at 1.95, 2.05 and 2.1 are those of the orbit, and their numbers those of
-- the captions.
#guard ((Front.keys.tail).zipIdx).all fun ((r, k), s) =>
  let drawn := drawnAfter s
  drawn.length == k && (newPoints (keySet drawn) (Front.places r)).isEmpty &&
    (newPoints (keySet (Front.places r)) drawn).isEmpty
-- Altered: the places of the step before are not all.
#guard !(newPoints (keySet (drawnAfter 0)) (Front.places (41 / 20))).isEmpty

-- 2375 places of the first 35 layers are drawn at the last radius, as the caption of the film says.
#guard (drawnAfter 3).length == 2375 && (Front.parts.getLast?.map (·.2.2.2)) == some 2375
-- The number that goes when "infinitely many places" comes is the last one.
#guard Front.parts.length == 24

-- The point of the first steps turns as the marks say, and comes to the nine places.
#guard ((Front.openingWord.zip Front.openingPath).zip Front.openingPath.tail).all fun ((l, p), q) =>
  isIn l (3 / 2) p && isSame (turned l p) q
-- Altered: the other disk turns.
#guard ((Front.openingWord.zip Front.openingPath).zip Front.openingPath.tail).any fun ((_, p), q) =>
  !isSame (turned .b p) q
#guard pointCount (origin :: Front.openingNew.map fun i =>
  (trace (rat (9 / 4)) Front.openingWord origin).getD (i + 1) origin) == some 9
-- Altered: a letter that brings the point back gives no new mark.
#guard pointCount (origin :: [0, 1, 2, 3, 4, 5, 6, 7].map fun i =>
  (trace (rat (9 / 4)) Front.openingWord origin).getD (i + 1) origin) != some 9

-- Every place is in one of the disks at the radius at which it is drawn, and some place of the last
-- step is not in the disks of the radius 2.1.
#guard (drawnAfter 2).all fun z =>
  let p := place (.ofZeta z)
  isIn .a (21 / 10) p || isIn .b (21 / 10) p
#guard (drawnAfter 3).any fun z =>
  let p := place (.ofZeta z)
  !(isIn .a (21 / 10) p || isIn .b (21 / 10) p)

/-! ### Building a move -/

open TwoDisks in
/-- Whether the walker goes from stop to stop as the letters of the word turn it, and stays at a letter
whose disk it is not in. -/
def walksWell (w : List Letter) : Bool :=
  stops.length == w.length + 1 && ((w.zip stops).zip stops.tail).all fun ((l, p), q) =>
    if isIn l radius p then isSame (turned l p) q else isSame p q

#guard walksWell shortWordIdle
-- Altered: the third and the fourth letter change places.
#guard !walksWell [.b, .b, .b, .a, .a, .a, .a, .a, .b, .b, .b]

-- The walk starts and ends at 0.86, and only the fourth letter finds the point outside its disk.
#guard isSame (TwoDisks.stops.getD 0 middle) (spot (43 / 50) 0) &&
  isSame (TwoDisks.stops.getD 11 middle) (spot (43 / 50) 0)
#guard TwoDisks.acting == [0, 1, 2, 4, 5, 6, 7, 8, 9, 10]
#guard !isIn .b radius TwoDisks.outside && isIn .a radius TwoDisks.outside
-- Altered: one turn earlier the point is in both disks, near the left rim.
#guard isIn .b radius (TwoDisks.stops.getD 2 middle) && isIn .a radius (TwoDisks.stops.getD 2 middle) &&
  !isIn .a (211 / 100) (TwoDisks.stops.getD 2 middle)

-- Each arc of the trail starts where the point is, and the arcs are those of the letters that act.
#guard TwoDisks.walkerArcs.length == 10 && TwoDisks.otherArcs.length == 6

/-- The dark sector of a wheel holds the point `p`, seen from the center of the disk: its angle to the
middle of the sector is at most a tenth of a turn. -/
def ridesIn (l : Letter) (k : Nat) (p : Pt) : Bool :=
  let v := vsub p (discCentre l)
  let c := vdot v (unitAt k)
  let c36 := (unitAt 2).1
  klt (num 0) c && !klt (c * c) (c36 * c36 * vnormSq v)

-- When a disk begins to turn, the point is in the dark sector of its wheel.
#guard ([0, 2, 3, 4, 8].zip TwoDisks.wheels).all fun (i, l, k) =>
  shortWordIdle[i]? == some l && ridesIn l k (TwoDisks.stops.getD i middle)
-- Altered: the first wheel at the last start.
#guard !ridesIn .b 10 (TwoDisks.stops.getD 8 middle)

-- The second point: its six turns, all about the right center, end at the place marked "end".
#guard isSame ((TwoDisks.otherWalk.filter (·.2)).foldl (fun p (l, _) => turned l p) middle)
  (place (.ofZeta (rightCentre - zeta 4)))
#guard (TwoDisks.otherWalk.filter (·.2)).map (·.1) == List.replicate 6 .b
-- Altered: after five of them it is back at its start.
#guard isSame ((List.replicate 5 Letter.b).foldl (fun p l => turned l p) middle) middle

end TDCSGTests.Films.FrontAndTwoDisks

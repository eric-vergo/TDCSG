/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Centers
import TDCSGTests.Films.Steps

/-!
# The films of the chapter "Following the centers": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered"
changes one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.Centers

open PILean PILean.Exact PILean.Scene TDCSGFigures TDCSGFigures.Films TDCSGFigures.Films.Centers
open PILean.Picture.Vec TDCSGFigures.Examples TDCSGFigures.Early

/-! ### The steps -/

#guard filmErrors Centers.films == []

#guard holdThePoint.pauses.map (·.1) == ["twice", "turn", "back", "window", "keep", "swing", "star",
  "arrows", "match", "count", "names"]
#guard nearIsNotEnough.pauses.map (·.1) == ["four", "nearer", "eight", "twelve", "twenty", "many",
  "row", "circle", "closer", "end"]

/-- Whether two points are the same. -/
def samePoint (p q : Pt) : Bool := vnormSq (vsub p q) == num 0

/-- Whether the objects are seen at the given places when the film rests at the step `step`: each
name with its place, compared with the exact center that the scene gives an object with a trail. -/
def standAt (s : Scene Num) (step : String) (places : List (String × Pt)) : Bool :=
  match s.pauses.find? (·.1 == step) with
  | none => false
  | some (_, t, _) =>
    let ready := ({ s with trails := places.map fun (n, _) => keepTrail n } : Scene Num).prepare
    places.all fun (n, p) => (s.deltaAt n t).visible &&
      (ready.centerAt n t).any fun x => samePoint x.point p

/-! ### Hold the point, move the disks -/

/-- The point `p` turned about `c` by `k` fifths of a full turn, counterclockwise. -/
def turnedBy (c : Pt) (k : Nat) (p : Pt) : Pt :=
  let v := vsub p c
  let z := arrow5 k
  vadd c (z.1 * v.1 - z.2 * v.2, z.1 * v.2 + z.2 * v.1)

/-- Whether each letter takes the point of the picture above from its place to the next, when a
fifth of a turn clockwise is a turn by `k` fifths. -/
def pointTurns (k : Nat) : Bool :=
  shortWord.zipIdx.all fun (l, i) =>
    samePoint (turnedBy (upperCenter l) k (upperPlace i)) (upperPlace (i + 1))

#guard pointTurns 4
-- Altered: counterclockwise.
#guard !pointTurns 1
#guard samePoint (upperPlace 0) (vadd upper heldPoint) && samePoint (upperPlace 10) (upperPlace 0)

/-- The frames of the word. -/
def wordFrames : List Examples.Frame := frames radiusSq shortX shortWord

/-- The left and the right center of the picture below after `i` letters. -/
def pairAt (i : Nat) : Pt × Pt :=
  let f := wordFrames.getD i default
  (placeOf f.1, placeOf (shift f.1 f.2 1))

/-- Whether a turn of the pair by `k` fifths about the center that acts gives the next pair. -/
def pairTurns (k : Nat) : Bool :=
  shortWord.zipIdx.all fun (l, i) =>
    let c := placeOf (pivot l (wordFrames.getD i default))
    let (a, b) := pairAt i
    let (a', b') := pairAt (i + 1)
    samePoint (turnedBy c k a) a' && samePoint (turnedBy c k b) b'

#guard pairTurns 1
-- Altered: clockwise, as the point turns in the picture above.
#guard !pairTurns 4

-- The scene itself, at the ends of its steps. The point below is moved in "turn" only.
#guard standAt holdThePoint "turn" [("held", turnedBy (spot 1 0) 4 heldPoint), ("left", middle)]
#guard standAt holdThePoint "back" [("held", heldPoint), ("left", (pairAt 1).1),
  ("right", (pairAt 1).2)]
#guard standAt holdThePoint "keep" [("held", heldPoint), ("left", (pairAt 2).1),
  ("right", (pairAt 2).2)]
#guard standAt holdThePoint "swing" [("held", heldPoint), ("left", (pairAt 7).1),
  ("right", (pairAt 7).2)]
#guard standAt holdThePoint "star" [("held", heldPoint), ("left", middle), ("right", spot 1 0)]
-- The four places outside the window rest in "swing", and all six centers in "star".
#guard standAt holdThePoint "swing"
  (outsidePlaces.zipIdx.map fun (n, i) => (s!"ring{i}", placeOf n))
#guard standAt holdThePoint "star" (("hub", placeOf hubLabel) ::
  leafLabels.zipIdx.map fun (n, j) => (s!"leaf{j}", placeOf n))
-- Altered: one step earlier the fourth center is not there yet.
#guard !standAt holdThePoint "swing" [("leaf3", placeOf (leafLabels.getD 3 default))]
-- Altered: the pair after one letter more.
#guard !standAt holdThePoint "keep" [("left", (pairAt 3).1), ("right", (pairAt 3).2)]

/-- Whether the place is in the window that is drawn. -/
def isInWindow (p : Pt) : Bool := !klt (halfRadius * halfRadius) (vnormSq (vsub p heldPoint))

#guard (hubLabel :: leafLabels).all fun n => isInWindow (placeOf n)
#guard outsidePlaces.length == 4 && outsidePlaces.all fun n => !isInWindow (placeOf n)
-- Altered: with the fifth place of the swing, which is the middle of the star.
#guard !(swungPlaces.all fun n => !isInWindow (placeOf n))

/-- Whether the left centers with the numbers `js` are at a distance between `lo` and `hi` from the
point. -/
def atDistance (js : List Nat) (lo hi : Rat) : Bool :=
  js.all fun j =>
    let d := vnormSq (vsub (placeOf (leafLabels.getD j default)) heldPoint)
    klt (num (lo * lo)) d && klt d (num (hi * hi))

-- The two dots on the right: at distance 1.057, and the radius of the window is 1.065.
#guard atDistance [2, 3] (10565 / 10000) (10575 / 10000) && halfRadius == num (1065 / 1000)
-- Altered: with the start.
#guard !atDistance [0, 2, 3] (10565 / 10000) (10575 / 10000)
#guard (hubLabel :: leafLabels).length == shortLabels.length &&
  shortLabels.all (hubLabel :: leafLabels).contains

/-- Whether the copy of the arrow `ζʲ⁺ᵏ`, moved to the left center number `j`, ends in the middle of
the star, for every `j`. -/
def arrowsFit (k : Nat) : Bool :=
  leafLabels.zipIdx.all fun (n, j) =>
    samePoint (vadd (placeOf n) (arrow5 ((j + k) % 5))) (placeOf hubLabel)

#guard arrowsFit 0
-- Altered: the next arrow at each center.
#guard !arrowsFit 1

-- The counters: each step changes one, and the ring stands where the counts say.
#guard shortMoves.all (·.isSome) && (List.range 5).all fun j => (counterValues j).length == 2
#guard standAt holdThePoint "count" [("here", placeOf (shortWalk.getD 2 default))]
#guard standAt holdThePoint "names" [("here", middle)]

/-! ### Near is not enough -/

-- Each walk makes steps of length one and ends at its label.
#guard (List.range 6).all fun k =>
  let w := nearWalk k
  w.getLast? == some (labelAt k) &&
    (w.zip w.tail).all fun (n, m) => (proj m - proj n).normSq == ⟨1, 0⟩
-- Altered: the end of the walk before it.
#guard !(List.range 5).any fun k => (nearWalk (k + 1)).getLast? == some (labelAt k)

/-- Whether the words for the distances are right to within `e`. -/
def distancesFit (words : List Rat) (e : Rat) : Bool :=
  words.zipIdx.all fun (q, k) =>
    let x := (nearPlace k).1
    klt (num (q - e)) x && klt x (num (q + e)) && (nearPlace k).2 == num 0

#guard distanceWords == ["2.236", "1.382", "0.854", "0.528", "0.326", "0.202"]
#guard distancesFit [2236 / 1000, 1382 / 1000, 854 / 1000, 528 / 1000, 326 / 1000, 202 / 1000]
  (1 / 2000)
-- Altered: the last place one thousandth nearer.
#guard !distancesFit [2236 / 1000, 1382 / 1000, 854 / 1000, 528 / 1000, 326 / 1000, 201 / 1000]
  (1 / 2000)

#guard standAt nearIsNotEnough "many" [("place5", nearPlace 5), ("ring5", nearPlace 5)]
-- Altered: the place before it.
#guard !standAt nearIsNotEnough "many" [("ring5", nearPlace 4)]

-- The walk and the counters: after the last step the numbers are those of the label.
#guard numbersAt (labelAt 5) 32 == ["steps32", "value0p10", "value1m8", "value2p3", "value3p3",
  "value4m8"]
/-- The names of the objects that are seen at the time `t`, among `ns`. -/
def seenAt (s : Scene Num) (t : Rat) (ns : List String) : List String :=
  let objects := (s.stateAt t).objs
  ns.filter fun n => ((objects.lookup n).getD {}).visible

/-- Whether the numbers with the names `ns`, and no others of the counters and steps, are seen at
the step `step`. -/
def showsNumbers (step : String) (ns : List String) : Bool :=
  let all := (List.range 33).map (s!"steps{·}") ++
    (List.range 5).flatMap fun j => (counterRange j).map (numberName j)
  match nearIsNotEnough.pauses.find? (·.1 == step) with
  | none => false
  | some (_, t, _) =>
      let seen := seenAt nearIsNotEnough t all
      seen.length == ns.length && ns.all seen.contains

#guard ["four", "nearer", "eight", "twelve", "twenty", "many"].zipIdx.all fun (step, k) =>
  showsNumbers step (numbersAt (labelAt k) ((nearWalk k).length - 1))
#guard showsNumbers "row" []
-- Altered: the counts of the step before.
#guard !showsNumbers "twelve" (numbersAt (labelAt 2) 8)

-- The small circle holds the places from the sixth row on, and none before.
#guard (List.range dotRows).all fun i =>
  klt (rowDistance (some i)) (num smallRadius) == decide (5 ≤ i)
-- Altered: a circle of the radius 1/3 holds one more.
#guard klt (rowDistance (some 4)) (num (1 / 3))

/-- Whether an enlargement by `φ` takes the place of each label to that of the label `d` rows before
it. -/
def movesRows (d : Nat) : Bool :=
  (List.range 14).all fun k => golden * (nearPlace (k + d)).1 == (nearPlace k).1

#guard movesRows 1
-- Altered: two rows at once.
#guard !movesRows 2

/-- Whether at the step `step`, after `u` enlargements, each label from the number `u` on has its
dot in its row, a full one in the first six rows, where the names are, and a small one after
them. -/
def rowsStand (step : String) (u : Nat) : Bool :=
  standAt nearIsNotEnough step ((List.range dotRows).map fun i =>
    ((if i < nameRows then "place" else "next") ++ toString (u + i),
      vadd sideStart (rowDistance (some i), num 0))) &&
  match nearIsNotEnough.pauses.find? (·.1 == step) with
  | none => false
  | some (_, t, _) =>
      let named := List.range (nameRows + enlargements)
      let small := List.range' nameRows (dotRows + enlargements - nameRows)
      ["name", "place"].all (fun kind =>
        seenAt nearIsNotEnough t (named.map (s!"{kind}{·}")) ==
          (List.range' u nameRows).map (s!"{kind}{·}")) &&
      seenAt nearIsNotEnough t (small.map (s!"next{·}")) ==
        (List.range' (u + nameRows) (dotRows - nameRows)).map (s!"next{·}")

#guard rowsStand "circle" 0 && rowsStand "closer" 5 && rowsStand "end" 8
-- Altered: one enlargement less.
#guard !rowsStand "closer" 4

/-- Whether the circle number `c`, and no other, is seen at the step `step`, after `u` enlargements,
and has the radius `smallRadius` there. -/
def circleStands (step : String) (c u : Nat) : Bool :=
  circleRadius c u == num smallRadius &&
  match nearIsNotEnough.pauses.find? (·.1 == step) with
  | none => false
  | some (_, t, _) =>
      seenAt nearIsNotEnough t ((List.range 3).map (s!"circle{·}")) == [s!"circle{c}"]

#guard circleStands "circle" 0 0 && circleStands "closer" 1 5 && circleStands "end" 2 8
-- Altered: the first circle after the enlargement, and the second one before it has grown.
#guard !circleStands "closer" 0 5 && !circleStands "closer" 1 4

/-- Whether the circle number `c`, as large as it is after `u` enlargements, holds in the picture
before any enlargement the labels that it is to hold: those from its row 5 on, and none before. -/
def circleHolds (c u : Nat) : Bool :=
  (List.range (dotRows + enlargements)).all fun k =>
    klt (nearPlace k).1 (circleRadius c u) == decide (circleTimes.getD c 0 + 5 ≤ k)

#guard circleHolds 0 0 && circleHolds 1 0 && circleHolds 2 0
-- Altered: a circle that has grown while the picture has not.
#guard !circleHolds 1 1

-- The two enlargements that the caption gives: `φ⁵`, about 11, and `φ³`, about 4.
#guard
  let cube := golden * golden * golden
  let fifth := cube * golden * golden
  klt (num 11) fifth && klt fifth (num (112 / 10)) && klt (num 4) cube && klt cube (num (43 / 10))

end TDCSGTests.Films.Centers

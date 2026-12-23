/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Centers
import TDCSGTests.Films.Steps

/-!
# The films of the chapter "Following the centers": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered" changes
one thing and requires that the check then fails.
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

/-- Whether the objects are seen at the given places when the film rests at the step `step`: each name
with its place, compared with the exact center that the scene gives an object with a trail. -/
def standAt (s : Scene Num) (step : String) (places : List (String × Pt)) : Bool :=
  match s.pauses.find? (·.1 == step) with
  | none => false
  | some (_, t, _) =>
    let ready := ({ s with trails := places.map fun (n, _) => keepTrail n } : Scene Num).prepare
    places.all fun (n, p) => (s.deltaAt n t).visible && (ready.centerAt n t).any fun x => samePoint x.point p

/-! ### Hold the point, move the disks -/

/-- The point `p` turned about `c` by `k` fifths of a full turn, counterclockwise. -/
def turnedBy (c : Pt) (k : Nat) (p : Pt) : Pt :=
  let v := vsub p c
  let z := arrow5 k
  vadd c (z.1 * v.1 - z.2 * v.2, z.1 * v.2 + z.2 * v.1)

/-- Whether each letter takes the point of the picture above from its place to the next, when a fifth
of a turn clockwise is a turn by `k` fifths. -/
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
#guard standAt holdThePoint "swing" (outsidePlaces.zipIdx.map fun (n, i) => (s!"ring{i}", placeOf n))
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

/-- Whether the small circle holds the places from the number `k` on and none before it, when the
picture is enlarged by `φᵘ`. -/
def circleHolds (u : Rat) (k : Nat) : Bool :=
  (List.range 18).all fun i => klt (shownDistance u i) (num smallRadius) == decide (k ≤ i)

#guard circleHolds 0 5 && circleHolds 5 10 && circleHolds 8 13
-- Altered: one place more.
#guard !circleHolds 0 4

-- The enlarged picture is the same: the place number `k + 5` is where the place number `k` was.
#guard [5, 8].all fun u => (List.range 6).all fun k =>
  shownDistance (u : Nat) (k + u) == shownDistance 0 k
-- Altered: one power of `φ` less.
#guard (List.range 6).all fun k => shownDistance 4 (k + 5) != shownDistance 0 k
-- The two enlargements that the captions give: about 11 times, and then about 4 times.
#guard klt (num 11) (goldenPower 5) && klt (goldenPower 5) (num (112 / 10))
#guard klt (num (42 / 10)) (goldenPower 3) && klt (goldenPower 3) (num (43 / 10))

end TDCSGTests.Films.Centers

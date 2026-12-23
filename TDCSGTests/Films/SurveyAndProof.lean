/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.SurveyAndProof
import TDCSGTests.Films.Steps

/-!
# The films of the chapters "What else is known" and "Checking the proof"

The steps of the films are checked, and the places that they draw are compared with the facts they
show. A line marked "altered" changes one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.SurveyAndProof

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures TDCSGFigures.Films TDCSGFigures.Films.SurveyAndProof

/-! ### The steps -/

#guard filmErrors SurveyAndProof.films == []

#guard criticalMap.pauses.map (·.1) ==
  ["radius", "four", "seven", "nine", "curve", "large", "band"]
#guard sentenceToProof.pauses.map (·.1) ==
  ["words", "lean", "halves", "infinite", "centers", "walls", "library", "check", "trust"]

/-! ### The map of critical radii -/

/-- Whether two numbers differ by at most `e`. -/
def near (e x y : Rat) : Bool := decide (x - y ≤ e ∧ y - x ≤ e)

/-- Whether the points are the four exact critical radii, to a millionth. -/
def areExact (ps : List (Nat × Rat × String)) : Bool :=
  ps.map (·.1) == Survey.exactRadii.map (·.order) &&
    (Survey.exactRadii.zip ps).all fun (x, _, r, _) =>
      x.isBetween (r - 1 / 1000000) (r + 1 / 1000000)

#guard areExact exactPoints
-- Altered: one point a hundred thousandth too high, and two points that change places.
#guard !areExact (exactPoints.map fun (n, r, w) => (n, if n = 8 then r + 1 / 100000 else r, w))
#guard !areExact (exactPoints.map fun (n, r, w) => (if n = 8 then 10 else if n = 10 then 8 else n,
r, w))

-- The curve goes through the places of the text for the orders 7, 9 and 11, and through `√5` at 4.
#guard [(7, 1583048), (9, 1391338), (11, 1278666), (4, 2236068)].all fun ((n : Nat), (m : Nat)) =>
  near (1 / 1000000) (lowerBound n) ((m : Rat) / 1000000)
-- Its values for the exact orders are the roots of `Survey.curveSq`.
#guard Survey.curveSq.all fun x =>
  x.isBetween (lowerBound x.order - 1 / 500000) (lowerBound x.order + 1 / 500000)

/-- The upper bound from the lower one, since `|1 - q|² = (g(n)² - 1) / 2`, with the constant `c`.
-/
def upperFrom (c n : Rat) : Rat :=
  let g := lowerBound n
  g + c * ((g * g - 1) / 2) * ((g * g - 1) / 2)

#guard bandOrders.all fun n => near (1 / 1000) (upperBound n) (upperFrom 272 n)
-- Altered: another constant.
#guard !bandOrders.all fun n => near (1 / 1000) (upperBound n) (upperFrom 271 n)
-- The band begins at 25, where the theorem does, and becomes narrower with every step.
#guard bandOrders.head? == some 25 && bandOrders.getLast? == some 60
#guard (bandOrders.zip bandOrders.tail).all fun (n, m) =>
  decide (upperBound m - lowerBound m < upperBound n - lowerBound n)

/-- Whether the radius `r` of the order `n` is not below the curve, but for the rounding of the
table, and not above the band. -/
def isHeld (n : Nat) (r : Rat) : Bool :=
  decide (lowerBound n - 1 / 100000 ≤ r) && (n < 25 || decide (r ≤ upperBound n))

#guard exactPoints.all fun (n, r, _) => isHeld n r && decide (lowerBound n < r)
#guard isHeld 7 sevenBounds.1 && isHeld 7 sevenBounds.2
#guard ([9, 11] ++ (List.range 48).map (· + 13)).all fun n => isHeld n (computedRadius n)
-- Altered: a value that belongs to the order before, a value of the order 7 below the curve, and an
-- order for which the table has no value.
#guard !isHeld 60 (computedRadius 26)
#guard !isHeld 7 (158 / 100)
#guard !isHeld 12 (computedRadius 12)

-- The inset shows both ends of the interval, 80 times as far apart as in the map; the upper number
-- in the picture is rounded up.
#guard near 0 (glassHeight sevenBounds.2 - glassHeight sevenBounds.1)
  (80 * (heightOf sevenBounds.2 - heightOf sevenBounds.1))
#guard [sevenBounds.1, sevenBounds.2].all fun r =>
  decide (51 / 10 < glassHeight r ∧ glassHeight r < 81 / 10)
#guard decide (sevenBounds.2 ≤ 162358 / 100000 ∧ 162357 / 100000 < sevenBounds.2)

-- The squeeze brings every mark to its place on the second map, and the order 60 into the picture.
#guard (List.range 56).all fun i =>
  let p := mapPoint (i + 5) 2
  (num squeeze * p.1, p.2) == widePoint (i + 5) 2
#guard decide (squeeze * orderAt 60 < 23 / 2 ∧ 23 / 2 < orderAt 13)

/-! ### From a sentence to its proof: the source -/

/-- The words of the text, with one space between two. -/
def spaced (s : String) : String :=
  " ".intercalate (((s.map fun c => if c == '\n' then ' ' else c).splitOn " ").filter (· != ""))

/-- The challenge, as it stands in the repository. -/
def challenge : String := spaced (include_str "../../Comparator/FiveDisk/Challenge.lean")

/-- Whether the challenge contains the text. -/
def isInChallenge (s : String) : Bool := (challenge.splitOn (spaced s)).length == 2

/-- The lines of the last picture from `a` to `b`, as one text. -/
def sourceText (a b : Nat) : String :=
  " ".intercalate (((leanLines.drop a).take (b + 1 - a)).map (·.2))

/-- The main theorem as the film draws it: its pieces by lines, and in a line from left to right. -/
def statementText : String :=
  let row := fun (y : Rat) => ((claimPieces.filter fun p => p.2.2.2.2.2 == y).mergeSort
    fun p q => decide (p.2.2.2.2.1 ≤ q.2.2.2.2.1)).map (·.2.2.2.1)
  " ".intercalate ("theorem finite_iff" :: row (37 / 10) ++ row 3)

#guard isInChallenge (sourceText 0 7)
#guard isInChallenge (sourceText 9 10)
#guard isInChallenge (statementText ++ " := by sorry")
-- Altered: `≤` in place of `<`, and another radius.
#guard !isInChallenge (statementText.replace "<" "≤")
#guard !isInChallenge ((sourceText 9 10).replace "3" "4")
-- The three parts are what `Proof.toTrust` lists.
#guard Proof.toTrust == [`FiveDisk.finite_iff, `FiveDisk.group, `FiveDisk.radius]
-- The words and the symbols go together as in the data.
#guard claimPieces.length == Proof.matching.length &&
  (claimPieces.zip Proof.matching).all fun (p, q) => (p.2.2.2.1.splitOn q.2).length == 2

/-! ### From a sentence to its proof: the tree -/

/-- Whether the box of the chapter holds the point. -/
def isInBox (chapter : Nat) (p : Pt) : Bool :=
  chapterBoxes.any fun (c, x, w, _) => c == chapter &&
    klt (num x) p.1 && klt p.1 (num (x + w)) && klt (num boxEdges.1) p.2 && klt p.2 (num boxEdges.2)

#guard nodePlaces.length == Proof.nodes.length && (nodePlaces.eraseDups).length == 16
-- Below the two halves, each statement is in the box of its chapter.
#guard Proof.nodes.zipIdx.all fun (n, i) => i < 4 || isInBox n.chapter (nodeAt i)
-- Altered: the dead end of the number 10 in the box of the walls.
#guard !isInBox 4 (nodeAt 10)

/-- Whether each line leads from a statement to one that is lower by at least two fifths of a unit.
-/
def leadsDown (at' : Nat → Pt) : Bool :=
  Proof.edges.all fun (i, j) => klt ((at' j).2 + num (39 / 100)) (at' i).2

#guard leadsDown nodeAt
-- Altered: a level line, and a line that goes up.
#guard !leadsDown fun i => if i = 9 then ((nodeAt 9).1, (nodeAt 8).2) else nodeAt i
#guard !leadsDown fun i => if i = 11 then vadd (nodeAt 11) (spot 0 (1 / 2)) else nodeAt i

/-- Whether a line of the list comes nearer than a fifth of a unit to a mark that it does not join.
-/
def crossesMark (es : List (Nat × Nat)) (at' : Nat → Pt) : Bool :=
  es.any fun (i, j) => (List.range 16).any fun k => k != i && k != j && k != 0 &&
    (List.range 25).any fun (t : Nat) =>
      let p := vadd (at' i) (vsmul (num ((t : Rat) / 24)) (vsub (at' j) (at' i)))
      klt (vnormSq (vsub p (at' k))) (num (1 / 25))

#guard !crossesMark Proof.edges nodeAt
-- Altered: the statement 12 on the line to the statement 11.
#guard crossesMark Proof.edges fun i =>
  if i = 12 then vsmul (num (1 / 2)) (vadd (nodeAt 7) (nodeAt 11)) else nodeAt i

/-- Whether every statement is marked as checked after all that it uses. -/
def afterUses (rounds : List (List Nat)) : Bool :=
  let when' := fun i => rounds.findIdx (·.contains i)
  Proof.edges.all fun (i, j) => i == 0 || when' j < when' i

#guard afterUses ((List.range 6).map atHeight)
#guard ((List.range 6).flatMap atHeight).length == 15
-- Altered: from the top down.
#guard !afterUses ((List.range 6).map atHeight).reverse
-- The lines to Mathlib start at the statements that use no other.
#guard leaves == [4, 5, 6, 9, 10, 13, 14, 15]
#guard axiomBoxes.map (·.1) == Proof.axioms.map toString

/-! ### From a sentence to its proof: the small pictures -/

-- The walk between the two walls touches the floors `-28` and `28` and goes no farther.
#guard Films.Box.boxFloors.foldl min 0 == -28 && Films.Box.boxFloors.foldl max 0 == 28
-- The six centers are in the window. Altered: the arrow `e₁` is outside.
#guard Examples.shortLabels.all (inWindow Examples.radiusSq Examples.shortX)
#guard !inWindow Examples.radiusSq Examples.shortX #[0, 1, 0, 0, 0]

end TDCSGTests.Films.SurveyAndProof

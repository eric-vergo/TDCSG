/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Box
import TDCSGFigures.Data.Films.Centers
import TDCSGFigures.Data.Films.Chord
import TDCSGFigures.Data.Films.Proof
import TDCSGFigures.Films.Walls.TipAndLine

/-!
# The film "From a sentence to its proof"

Beside each piece of the main theorem in words comes a piece of its statement in Lean, and copies of
these pieces make the statement. From it grows the tree of the statements that it rests on
(`Proof.nodes`, `Proof.edges`), in four boxes with a small picture of the chapter of each.
The tree stands on the library Mathlib and three axioms.
The marks of the statements are filled from the axioms up, and in the end only the statement and the
definitions that it uses remain, as they stand in `Comparator/FiveDisk/Challenge.lean`.

The plane of the film is that of the page, with 30 points for a unit. The tree is exact: it has the
statements and the uses of the data, which `TDCSGExamples.ProofTree` compares with the proof. Which
words go with which symbols, the places of the marks and the lines down to Mathlib are an
illustration.

## Main definitions

* `leanLines`, `leanTex`: the source of the challenge, and a line of it as a formula.
* `chordPicture`, `centersPicture`, `boxPicture`, `lensPicture`: the small pictures.
* `sentenceToProof`: the film.
-/

namespace TDCSGFigures.Films.SurveyAndProof

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Films.Proof

/-! ### Lines of Lean -/

/-- A symbol of Lean in LaTeX. -/
def leanSymbol : Char → Option String
  | 'ℝ' => some "\\mathbb{R}" | 'ℂ' => some "\\mathbb{C}"
  | '∃' => some "\\exists" | '∀' => some "\\forall"
  | '∈' => some "\\in "
  | '↔' => some "\\leftrightarrow " | '√' => some "\\surd " | 'π' => some "\\pi "
  | '{' => some "\\{" | '}' => some "\\}" | '|' => some "\\mid " | '/' => some "\\,/\\," | _ => none

/-- The characters around which the typesetter leaves a space of its own, so that a space of the
source beside them is dropped. -/
def spacesItself (c : Char) : Bool := "∈↔=<:+*-|/,".contains c

/-- A line of Lean as a formula: the words in typewriter letters, the symbols as in a formula. -/
def leanTex (line : String) : String :=
  let cs := line.toList
  let rec go : (before : Char) → List Char → String
    | _, [] => ""
    | b, c :: cs =>
      let s :=
        if c == ' ' then
          if spacesItself b || (cs.head?.any spacesItself) then "" else "\\ "
        else (leanSymbol c).getD <|
          if c.isAlphanum || c == '_' then
            "\\mathtt{" ++ (if c == '_' then "\\_" else c.toString) ++ "}"
          else c.toString
      s ++ go c cs
  "$" ++ go ' ' cs ++ "$"

/-- The definitions and the main theorem of the challenge, as they stand in
`Comparator/FiveDisk/Challenge.lean` but for the breaks of the lines, each line with its indentation
and its number from the top. The number 13 is the main theorem. -/
def leanLines : List (Nat × String) :=
  [ (0, "noncomputable def group (r : ℝ) :"),
    (4, "Subgroup (Equiv.Perm ℂ) := by"), (2, "classical"),
    (2, "exact Subgroup.closure {g |"), (4, "∃ c ∈ ({-1, 1} : Set ℂ), ∀ z : ℂ,"),
    (6, "g z = if z ∈ closedBall c r then"), (8, "c + exp (-(2 * π * I / 5)) * (z - c)"),
    (6, "else z}"), (0, ""), (0, "noncomputable abbrev radius : ℝ :="),
    (4, "√(3 + (1 + √5) / 2)"), (0, "") ]

/-- The distance of two lines. -/
def linePitch : Rat := 7 / 10

/-- The place of the line number `k` in the last picture of the film, with the indentation `d`. -/
def linePlace (k d : Nat) : Pt := spot (4 / 5 + d * 9 / 50) (52 / 5 - k * linePitch)

/-- A piece of the source with the left end of its baseline at `p`. -/
def codeAt (p : Pt) (line : String) : Elem Num := tag p (leanTex line) .baseWest

/-! ### The claim in words and in Lean -/

/-- The pieces of the claim in words, with the horizontal place and the height of their left end,
and the pieces of the statement that they turn into, with their places. -/
def claimPieces : List (String × Rat × Rat × String × Rat × Rat) :=
  [ ("For every radius $r$", 15 / 4, 48 / 5, "(r : ℝ) :", 15 / 2, 37 / 10),
    ("the group of the two disks", 15 / 4, 87 / 10, "(group r)", 26 / 5, 3),
    ("is finite", 15 / 4, 39 / 5, "Finite", 73 / 20, 3),
    ("exactly when", 15 / 4, 69 / 10, "↔", 147 / 20, 3),
    ("$r$ is smaller than", 15 / 4, 6, "r <", 8, 3),
    ("$\\sqrt{3+\\varphi}$.", 159 / 20, 6, "radius", 177 / 20, 3) ]

/-- The way of the words to the left, which makes room for the symbols beside them. -/
def toLeft : Pt := spot (-57 / 20) 0

/-- The place of the piece `i` of the statement beside its words. -/
def besideWords (i : Nat) : Pt :=
  let y := (claimPieces.getD i default).2.2.1
  spot (if i == 5 then 48 / 5 else 87 / 10) y

/-- The way of the piece `i` from its words to its place in the statement. -/
def toStatement (i : Nat) : Pt :=
  let (_, _, _, _, x, y) := claimPieces.getD i default
  vsub (spot x y) (besideWords i)

/-- The dotted line from the words of the line `i` to their symbols: from the end of the words, as
it is on the page, to the symbols. -/
def leader (i : Nat) : Elem Num :=
  let x := [27 / 5, 73 / 10, 29 / 10, 21 / 5, 73 / 10].getD i 0
  let y := (claimPieces.getD i default).2.2.1 + 3 / 20
  segment (.pt (spot x y)) (.pt (spot (42 / 5) y)) |>.stroke (ink quietRole) |>.dotted |>.width (3
  / 2)

/-- The way of the statement from its first place to the top of the tree, and from there to the end
of the source. -/
def toTop : Pt := spot 0 (34 / 5)
@[inherit_doc toTop] def toEnd : Pt := spot (-5 / 2) (-17 / 2)

/-- The names of the pieces of the statement. -/
def statementParts : List String := "head" :: (List.range 6).map fun i => s!"lean{i}"

/-! ### The tree -/

/-- The places of the statements of `Proof.nodes`, in their order. The first is the statement
itself. -/
def nodePlaces : List Pt :=
  [ spot (13 / 2) (189 / 20), spot (13 / 2) (177 / 20), spot (43 / 10) (81 / 10),
    spot (109 / 10) (81 / 10), spot (201 / 20) (13 / 2), spot (221 / 20) (13 / 2),
    spot (241 / 20) (13 / 2), spot 5 (32 / 5), spot (43 / 20) (32 / 5), spot (19 / 20) (32 / 5),
    spot (79 / 20) (32 / 5), spot (83 / 10) (137 / 20), spot 7 (127 / 20), spot (177 / 20) (31 / 5),
    spot (131 / 20) (57 / 10), spot (149 / 20) (57 / 10) ]

/-- The place of the statement number `i`. -/
def nodeAt (i : Nat) : Pt := nodePlaces.getD i middle

/-- The mark of a statement: an open ring. -/
def nodeMark (i : Nat) : Elem Num :=
  node "" "" |>.pos (.pt (nodeAt i)) |>.shape .circle |>.innerSep 0 |>.minSize 9 9
    |>.paint (.flat .page true) |>.stroke .ink |>.width (3 / 2)

/-- The mark of a statement that is checked: a filled point. -/
def doneMark (i : Nat) : Elem Num := marker (nodeAt i) .circle 11 (ink goodRole)

/-- The line from the statement `i` to the statement `j` that it uses. -/
def edgeLine (i j : Nat) : Elem Num :=
  segment (.pt (nodeAt i)) (.pt (nodeAt j)) |>.width 1

/-- The statements that use no other of the list. -/
def leaves : List Nat :=
  (List.range nodes.length).filter fun i => edges.all (·.1 != i)

/-- The length of the longest way down from the statement `i`, for `fuel` at least that length. -/
def heightAbove (fuel i : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 => ((edges.filter (·.1 == i)).map fun e => heightAbove fuel e.2 + 1).foldl max 0

/-- The chapters of the tree, each with the left edge and the width of its box and a word for it. -/
def chapterBoxes : List (Nat × Rat × Rat × String) :=
  [(3, 1 / 10, 29 / 10, "centers"), (5, 63 / 20, 14 / 5, "a box"), (4, 61 / 10, 33 / 10, "walls"),
    (2, 19 / 2, 34 / 10, "a chord")]

/-- The lower and the upper edge of the boxes. -/
def boxEdges : Rat × Rat := (57 / 20, 71 / 10)

/-! ### The small pictures -/

/-- The element `e`, drawn `k` times as large, with its origin at `p`. -/
def shrunk (e : List (Elem Num)) (k : Rat) (p : Pt) : Elem Num :=
  scope e |>.scale (num k) |>.shift p

/-- Chapter 2: the disks at the critical radius, rounded, and the three pieces of the chord. -/
def chordPicture (p : Pt) : Elem Num :=
  let reach := num (2148961 / 1000000)
  shrunk ([ disk (.pt (spot (-1) 0)) reach |>.stroke (ink leftRole),
      disk (.pt (spot 1 0)) reach |>.stroke (ink rightRole) ] ++
    Chord.pieces.zipIdx.map fun ((a, b), i) =>
      segment (.pt (Chord.chordPoint a.1 a.2).toReal) (.pt (Chord.chordPoint b.1 b.2).toReal)
        |>.stroke (ink (pieceRole (i + 1))) |>.width (7 / 2)) (9 / 25) p

/-- Chapter 3: the window of the short walk with the six centers. -/
def centersPicture (p : Pt) : Elem Num :=
  let at' := fun (n : Label) => vsub (proj n).toReal (spot shortX 0)
  let small := fun (n : Label) =>
    if weight n == 0 then marker (at' n) .circle 7 (ink leftRole)
    else marker (at' n) .rect 7 (ink rightRole)
  shrunk (windowCircle middle (num (radius / 2)) ::
    (Centers.shortWalk.zip Centers.shortWalk.tail).map (fun (n, m) =>
      segment (.pt (at' n)) (.pt (at' m)) |>.width 1) ++ shortLabels.map small) (4 / 5) p

/-- Chapter 4: the lens of a slanted step and the line beyond which every center is a dead end. -/
def lensPicture (p : Pt) : Elem Num :=
  shrunk
    ([region (draw (Walls.lensShape radius)) (ink lensRole) (3 / 10)] ++ Walls.beyond radius ++
      [ draw (Walls.lensShape radius) |>.stroke (ink lensRole),
        windowCircle middle (Walls.edgeOf radius),
        Walls.lineAt radius (-11 / 10) (11 / 10) ]) (13 / 20) p

/-- Chapter 5: a counter along the walk of `boxWalk`, between the floors of its two dead ends. -/
def boxPicture (p : Pt) : Elem Num :=
  let place := fun (k : Nat) (m : Int) => spot ((k : Rat) / 120 - 53 / 48) ((m : Rat) * 3 / 112)
  let wall := fun (m : Int) =>
    segment (.pt (place 0 m)) (.pt (place 265 m)) |>.stroke (ink goodRole) |>.width boldLine
  scope [ polyline (Box.boxFloors.zipIdx.map fun (m, k) => .pt (place k m)) |>.width 1,
    wall (-28), wall 28 ] |>.shift p

/-- The box of a chapter, with its picture and its words. -/
def chapterBox (c : Nat) (x w : Rat) (word : String) : Elem Num :=
  let m := x + w / 2
  let picture := match c with
    | 2 => chordPicture (spot m (24 / 5))
    | 3 => centersPicture (spot m (24 / 5))
    | 4 => lensPicture (spot (m + 1 / 10) (93 / 20))
    | _ => boxPicture (spot m (24 / 5))
  scope [ box (spot x boxEdges.1) (spot (x + w) boxEdges.2) |>.rounded 6
      |>.paint (.flat .page true) |>.faint |>.width 1,
    picture, tag (spot m (7 / 2)) word .base,
    tag (spot m (61 / 20)) s!"Chapter {c}" .base (ink quietRole) ]

/-! ### The film -/

/-- The words of the two halves, in boxes at the places of their statements. -/
def halfBox (i : Nat) (w : Rat) (words : String) (role : String) : Elem Num :=
  let p := nodeAt i
  scope [ box (vsub p (spot (w / 2) (7 / 20))) (vadd p (spot (w / 2) (7 / 20))) |>.rounded 6
      |>.paint (.flat .page true) |>.stroke (ink role) |>.width (3 / 2),
    tag p words .center (ink role) ]

/-- The name of the line of a use. -/
def edgeName (e : Nat × Nat) : String := s!"edge{e.1}to{e.2}"

/-- The lines to the statements `js` are drawn, and then their marks come. -/
def grow (js : List Nat) : List (Clip Num) :=
  [ allIn (4 / 5) ((edges.filter fun e => js.contains e.2).map fun e => create (edgeName e)),
    allIn showTime (js.map fun j => fadeIn s!"node{j}") ]

/-- The words of a line of the last picture as the object `line-k`. -/
def sourceLines : List (Elem Num) :=
  leanLines.zipIdx.filterMap fun ((d, line), k) =>
    if line.isEmpty then none else some (codeAt (linePlace k d) line |>.named s!"line{k}")

/-- The names of the lines from `a` to `b` of the last picture that are not empty. -/
def linesFrom (a b : Nat) : List String :=
  (List.range leanLines.length).filterMap fun k =>
    if a ≤ k && k ≤ b && (leanLines[k]?.any fun l => !l.2.isEmpty) then some s!"line{k}" else none

/-- The three axioms, each with the left edge and the width of its box. -/
def axiomBoxes : List (String × Rat × Rat) :=
  [("propext", 1 / 10, 3), ("Classical.choice", 7 / 2, 26 / 5), ("Quot.sound", 91 / 10, 19 / 5)]

/-- The statements whose longest way down has the length `h`, without the main theorem. They are
marked as checked together, after all that they use. -/
def atHeight (h : Nat) : List Nat :=
  (List.range nodes.length).filter fun i => i != 0 && heightAbove nodes.length i == h

/-- The mark of the statement `i` that is checked: on the statement, or at the corner of its box. -/
def checkedMark (i : Nat) : Elem Num :=
  match i with
  | 2 => marker (vadd (nodeAt 2) (spot (-9 / 5) (7 / 20))) .circle 11 (ink goodRole)
  | 3 => marker (vadd (nodeAt 3) (spot (-39 / 20) (7 / 20))) .circle 11 (ink goodRole)
  | i => doneMark i

/-- The hook beside the main theorem when all of it is checked. -/
def hook : Elem Num :=
  polyline [.pt (spot (54 / 5) (101 / 10)), .pt (spot (111 / 10) (49 / 5)),
    .pt (spot (117 / 10) (53 / 5))] |>.stroke (ink goodRole) |>.width 4

/-- What the three parts of the last picture are for, beside them. -/
def notes : List (Elem Num) :=
  [(0, "the group"), (9, "the radius"), (12, "the claim")].map fun ((k : Nat), words) =>
    tag (spot (127 / 10) (52 / 5 - k * linePitch)) words .baseEast (ink quietRole)
      |>.named s!"note{k}"

/-- Everything of the tree but the statement. -/
def treeParts : List String :=
  edges.map edgeName ++ (List.range 15).map (fun i => s!"node{i + 1}") ++
    (List.range 15).map (fun i => s!"done{i + 1}") ++
    chapterBoxes.map (fun b => s!"box{b.1}") ++ ["library", "roots", "axioms", "hook"]

/-- **From a sentence to its proof.** -/
def sentenceToProof : Scene Num := withPoster (name := "check")
  { title := "From a sentence to its proof"
    description := "The main theorem in five lines of words. Beside each piece comes a \
      piece of a formal statement. A tree of smaller statements grows under it, in four boxes \
      with pictures of a chord, of centers, of walls and of a walk between two walls. It stands \
      on the library Mathlib and three axioms. The statements are marked as checked from the \
      bottom up. At the end only the statement and two definitions are left."
    width := filmWidth
    frame := { center := (13 / 2, 11 / 2), height := 11, aspect := 13 / 11 }
    stage :=
      claimPieces.zipIdx.map (fun ((words, x, y, _), i) =>
        tag (spot x y) words .baseWest |>.textSize 16 |>.named s!"word{i}") ++
      [codeAt (spot (33 / 10) (37 / 10)) "theorem finite_iff" |>.named "head"] ++
      claimPieces.zipIdx.map (fun ((_, _, _, line, _), i) =>
        codeAt (besideWords i) line |>.named s!"cell{i}") ++
      claimPieces.zipIdx.map (fun ((_, _, _, line, _), i) =>
        codeAt (besideWords i) line |>.named s!"lean{i}") ++
      (List.range 5).map (fun i => leader i |>.named s!"leader{i}") ++
      chapterBoxes.map (fun (c, x, w, word) => chapterBox c x w word |>.named s!"box{c}") ++
      [ scope (leaves.map fun i =>
          segment (.pt ((nodeAt i).1, num boxEdges.1)) (.pt ((nodeAt i).1, num 2)) |>.width 1)
          |>.named "roots" ] ++
      edges.map (fun e => edgeLine e.1 e.2 |>.named (edgeName e)) ++
      (List.range 15).map (fun i => match i + 1 with
        | 2 => halfBox 2 (18 / 5) "finite below" finiteRole |>.named "node2"
        | 3 => halfBox 3 (39 / 10) "infinite from there" infiniteRole |>.named "node3"
        | j => nodeMark j |>.named s!"node{j}") ++
      (List.range 15).map (fun i => checkedMark (i + 1) |>.named s!"done{i + 1}") ++
      [ scope [ box (spot (1 / 10) (13 / 10)) (spot (129 / 10) 2) |>.rounded 6
            |>.paint (.flat .page true) |>.stroke .ink |>.width (3 / 2),
          tag (spot (13 / 2) (33 / 20)) "the library Mathlib" ] |>.named "library",
        scope (axiomBoxes.flatMap fun (name, x, w) =>
          [ box (spot x (1 / 5)) (spot (x + w) (9 / 10)) |>.rounded 6 |>.stroke .ink
              |>.width (3 / 2),
            tag (spot (x + w / 2) (11 / 20)) (leanTex name) ]) |>.named "axioms",
        hook |>.named "hook" ] ++
      sourceLines ++ notes
    play :=
      [ beat "words" "The claim, in words."
          [lagged (1 / 3) ((List.range 6).map fun i => fadeIn s!"word{i}")],
        beat "lean" "The same claim, piece by piece, in a language that a computer can check."
          (allIn 1 ((List.range 6).map fun i => slide s!"word{i}" toLeft) ::
            (List.range 5).map (fun i => seq [create s!"leader{i}" |>.during (1 / 2),
              together (fadeIn s!"cell{i}" :: if i == 4 then [fadeIn "cell5"] else [])]) ++
            fadeIn "head" :: [0, 2, 1, 3, 4, 5].map fun i =>
              seq [appear s!"lean{i}", slide s!"lean{i}" (toStatement i) |>.during (3 / 5)]),
        beat "halves" "It has two halves: finite below the critical radius, infinite from there on."
          ([ allIn showTime ((List.range 6).flatMap (fun i =>
              [fadeOut s!"word{i}", fadeOut s!"cell{i}"]) ++
                (List.range 5).map fun i => fadeOut s!"leader{i}"),
             allIn moveTime (statementParts.map fun n => slide n toTop) ] ++ grow [1] ++
            grow [2, 3]),
        beat "infinite" "The infinite half: three words slide the three pieces of a chord, for \
            ever. You have seen this in Chapter 2."
          (fadeIn "box2" :: grow [4, 5, 6]),
        beat "centers" "The finite half: a place is a center and a turn, and the centers stay in \
            the window."
          (fadeIn "box3" :: grow [8] ++ grow [9]),
        beat "walls" "Walls keep the counters of the centers in a box. So there are finitely many \
            places."
          (fadeIn "box5" :: grow [7] ++ grow [10] ++ fadeIn "box4" :: grow [11, 12] ++
            grow [13, 14, 15]),
        beat "library" "At the bottom are the library Mathlib and three standard axioms."
          [ create "roots", fadeIn "library", fadeIn "axioms" ],
        beat "check" "A computer has checked every statement, from the axioms up."
          ([allIn 1 [flash "axioms" (.named goodRole)], 
            allIn 1 [flash "library" (.named goodRole)]] ++
            (List.range 6).map (fun h => allIn (1 / 2) ((atHeight h).map fun i =>
              fadeIn s!"done{i}")) ++ [create "hook"]),
        beat "trust" "To trust the result you need to read only this much: the claim and two \
            definitions."
          [ allIn showTime (treeParts.map fadeOut),
            allIn moveTime (statementParts.map fun n => slide n toEnd),
            fadeIn "note12",
            allIn showTime ((linesFrom 0 7 ++ ["note0"]).map fadeIn), wait (4 / 5),
            allIn showTime ((linesFrom 9 10 ++ ["note9"]).map fadeIn) ] ] }

end TDCSGFigures.Films.SurveyAndProof

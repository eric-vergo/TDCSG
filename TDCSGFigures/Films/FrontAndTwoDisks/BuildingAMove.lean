/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.TwoDisks
import TDCSGFigures.Films.FrontAndTwoDisks.Turning

/-!
# The film "Building a word, one turn at a time"

The word `shortWordIdle`, `b b a b a a a a b b b`, is played on the point `0.86` in two disks of the
radius `2.13`. Each letter is written as its disk turns. The fourth one finds the point outside its
disk and is written in parentheses. At the end the same word is played on the point `0`, which it does
not bring home, and is written in a second row, again with the letters that do nothing in parentheses.

The turns about the right center move the point on a circle of the radius `0.14`, too small to be
seen beside the disks, so an inset shows the neighborhood of that center four times larger.

All places are exact, also during the turns, which are clips by a fifth about the centers. The
lists `idleWalk` and `otherWalk` say which letters move the points.

## Main definitions

* `buildingAMove`: the film.
-/

namespace TDCSGFigures.Films.TwoDisks

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early TDCSGFigures.Examples

/-! ### The two walks -/

/-- The places of the followed point: its start, and its place after each letter. -/
def stops : List Pt :=
  (idleWalk.head?.map fun (_, z, _) => place z).toList ++ idleWalk.map fun (_, _, z, _) => place z

/-- The numbers of the letters that move the point. -/
def acting : List Nat := (idleWalk.zipIdx.filter (·.1.2.2.2)).map (·.2)

/-- The place of the point after the third letter, outside the right disk. -/
def outside : Pt := stops.getD 3 middle

/-- The letters of the word, each with whether it moves the point `0`. -/
def otherWalk : List (Letter × Bool) :=
  (shortWordIdle.zip (trace radiusSq shortWordIdle origin)).map fun (l, z) => (l, l.covers radiusSq z)

/-- On the point `0` the word acts by its six letters `b` alone. It ends at `1 - ζ⁴`, and not at `0`. -/
theorem otherWalk_ends :
    otherWalk.map (·.2) = shortWordIdle.map (· == .b) ∧
      ((trace radiusSq shortWordIdle origin).getLast? == some (rightCentre - zeta 4)) = true ∧
      (rightCentre - zeta 4 == origin) = false := by
  decide +kernel

/-! ### The word as a row of letters -/

/-- The place of the letter number `i` in the row number `row`. -/
def slot (i : Nat) (row : Nat := 0) : Pt :=
  spot (-303 / 100 + 21 / 50 * i) (57 / 20 - 12 / 25 * row)

/-- A letter as it is written. -/
def letterTex (l : Letter) : String := if l == .a then "a" else "b"

/-- The letters in the row number `row`, as the objects `name0`, `name1`, …; a letter that does not
move the point is in the color of small words and in parentheses. -/
def wordRow (name : String) (row : Nat) (letters : List (Letter × Bool)) : List (Elem Num) :=
  letters.zipIdx.map fun ((l, acts), i) =>
    (if acts then tag (slot i row) s!"${letterTex l}$" .base (ink (discRole l))
      else tag (slot i row) s!"$({letterTex l})$" .base (ink quietRole))
      |>.textSize 19 |>.named s!"{name}{i}"

/-! ### The disks while they turn -/

/-- The wheels of the film, each with its disk and the direction of its dark sector in twentieths of a
turn: first those for the followed point, then those for the point `0`. A new wheel comes in when a
disk turns again, so that the point that is carried lies in the dark sector. -/
def wheels : List (Letter × Nat) :=
  [(.b, 10), (.a, 0), (.b, 13), (.a, 16), (.b, 2),
    (.b, 10), (.a, 0), (.b, 2), (.a, 0), (.b, 18)]

/-- The arc on which the letter `l` carries a point from `p`. Drawn at the rate of the turn it is the
trail of the point: the length drawn grows as the angle does. The film draws these arcs one by one
since the writer of the page follows a trail of the scene by samples, which takes far longer. -/
def arcFrom (l : Letter) (p : Pt) : Elem Num :=
  draw (.segs [.move (.pt p), .arcBy (.pt (discCentre l)) fifth]) |>.cap .round
    |>.onLayer .background

/-- The arcs of the followed point, as the objects `arc0`, `arc1`, … with the numbers of the letters. -/
def walkerArcs : List (Elem Num) :=
  (idleWalk.zipIdx.filter (·.1.2.2.2)).map fun ((l, z, _, _), i) =>
    arcFrom l (place z) |>.stroke (ink focusRole) |>.width 3 |>.named s!"arc{i}"

/-- The arcs of the point `0`, as the objects `otherArc0`, `otherArc1`, …. -/
def otherArcs : List (Elem Num) :=
  let path := trace radiusSq shortWordIdle origin
  ((otherWalk.zip path).zipIdx.filter (·.1.1.2)).map fun (((l, _), z), i) =>
    arcFrom l (place (.ofZeta z)) |>.width (8 / 5) |>.named s!"otherArc{i}"

/-- The disk of the letter `l` turns by a fifth, shown by the wheel number `k`, and carries the
objects `ns`. -/
def turnDisk (k : Nat) (l : Letter) (ns : List String) (d : Rat) : Clip Num :=
  together ((s!"wheel{k}" :: ns).map fun n => turnAbout n (discCentre l) fifth) |>.during d

/-- The letter number `i` of the word: it is written, its disk turns, and the point is carried if
the letter acts. The place it comes to is marked. -/
def play (k i : Nat) (d : Rat) : Clip Num :=
  match idleWalk[i]? with
  | some (l, _, _, true) => together
      [turnDisk k l ["walker"] d, create s!"arc{i}" |>.during d, fadeIn s!"letter{i}", seq [wait (d - 1 / 4), fadeIn s!"stop{i}"
        |>.during (1 / 4)]]
  | some (l, _, _, false) => together [turnDisk k l [] d, fadeIn s!"letter{i}"]
  | none => wait 0

/-- The letters `is` one after the other, with the wheel number `k` while they turn. -/
def playAll (k : Nat) (is : List Nat) (d : Rat := moveTime) : List (Clip Num) :=
  [fadeIn s!"wheel{k}"] ++
    is.flatMap (fun i => [play k i d, wait (1 / 5)]) ++ [fadeOut s!"wheel{k}"]

/-- The letters `is` on the point `0`, faster. Each is written in the second row when it is played. -/
def replayAll (k : Nat) (is : List Nat) : List (Clip Num) :=
  [fadeIn s!"wheel{k}" |>.during (1 / 4)] ++
    is.flatMap (fun i =>
      match otherWalk[i]? with
      | some (l, acts) =>
        let d : Rat := if acts then 7 / 10 else 1 / 2
        [ together ([turnDisk k l (if acts then ["other"] else []) d,
              fadeIn s!"again{i}" |>.during (2 / 5)] ++
            if acts then [create s!"otherArc{i}" |>.during d] else []), wait (1 / 5) ]
      | none => []) ++
    [fadeOut s!"wheel{k}" |>.during (1 / 4)]

/-! ### The film -/

/-- The frame of the film. -/
def moveFrame : Scene.Frame := { center := (0, 17 / 20), height := 31 / 5, aspect := 67 / 62 }

/-- An arrow around the disk of a letter, which shows the way it turns, with the letter. It fades in:
a bent arrow that is drawn has a tip that turns, which the writer follows with great effort. -/
def turnSign (l : Letter) : Elem Num :=
  let c := discCentre l
  let k := if l == .a then 9 else 3
  let q := 57 / 25
  scope
    [ draw (.segs [.move (.pt (vadd c (vsmul (num q) (unitAt k)))), .arcBy (.pt c) (-1 / 10)])
        |>.stroke (ink (discRole l)) |>.width (8 / 5) |>.tips { head := [{}] },
      tag (vadd c (vsmul (num (263 / 100)) (unitAt (k - 1)))) s!"${letterTex l}$" .center
        (ink (discRole l)) |>.textSize 19 ]

/-- The inset about the right center, four times larger. -/
def nearRight : Inset :=
  closeUp moveFrame "glass" (1, 0) (2 / 5)
    (495 / 670, 460 / 620) (655 / 670, 1)

/-- An open ring of the size `d` points: the mark of a start, and the second point. -/
def hollow (p : Pt) (d : Rat) : Elem Num :=
  node "" "" |>.pos (.pt p) |>.shape .circle |>.innerSep 0 |>.minSize d d
    |>.paint (.flat .page true) |>.stroke .ink |>.width 2

/-- **Building a word, one turn at a time.** -/
def buildingAMove : Scene Num := withPoster (name := "word")
  { title := "Building a word, one turn at a time"
    description := "Two overlapping disks and a point near the right center. The word b b a b a a a a \
      b b b is written letter by letter, and with each letter a disk turns clockwise by a fifth. The \
      fourth letter finds the point outside the right disk, and the point stays. After the last \
      letter the point is back where it began. Then the same word is played on another point, which \
      does not come back."
    width := filmWidth
    frame := moveFrame
    stage :=
      wheels.zipIdx.map (fun ((l, k), i) => wheel l radius k |>.named s!"wheel{i}") ++
      walkerArcs ++ otherArcs ++
      [ lensTint radius |>.named "lens",
        disk (.pt (discCentre .a)) (num radius) |>.stroke (ink leftRole) |>.width (8 / 5)
          |>.named "left",
        disk (.pt (discCentre .b)) (num radius) |>.stroke (ink rightRole) |>.width (8 / 5)
          |>.named "right",
        leftCenter (discCentre .a) |>.named "leftCenter",
        rightCenter (discCentre .b) |>.named "rightCenter",
        turnSign .a |>.named "signA", turnSign .b |>.named "signB" ] ++
      wordRow "letter" 0 (idleWalk.map fun (l, _, _, acts) => (l, acts)) ++
      wordRow "again" 1 otherWalk ++
      ((stops.tail.zipIdx.filter fun (_, i) => i ∈ acting).map fun (p, i) =>
        landing p |>.named s!"stop{i}") ++
      [ segment (.pt (discCentre .b)) (.pt outside) |>.stroke (ink quietRole) |>.dashed
          |>.named "reach",
        tag (spot (12 / 5) (113 / 50)) "enlarged $4\\times$" .north (ink quietRole)
          |>.named "factor",
        hollow (stops.headD middle) 8 |>.named "home",
        tag (vsub (stops.headD middle) (spot (9 / 50) 0)) "start" .east |>.named "homeWord",
        point (stops.headD middle) |>.named "walker",
        brace (.pt (vadd (slot 10) (spot (3 / 20) (-1 / 8))))
          (.pt (vadd (slot 0) (spot (-3 / 20) (-1 / 8)))) |>.named "brace",
        tag (vadd (slot 5) (spot 0 (-2 / 5))) "a word" .north |>.named "wordName",
        marker (vadd (slot 11) (spot 0 (2 / 25))) .circle 9 .ink |>.named "rowPoint",
        hollow (vadd (slot 11 1) (spot 0 (2 / 25))) 9 |>.named "rowOther",
        hollow middle 7 |>.faint |>.named "otherStart",
        hollow middle 10 |>.named "other",
        tag (spot (-7 / 50) 0) "start" .east |>.named "startWord",
        tag (vadd (place (.ofZeta (rightCentre - zeta 4))) (spot (-3 / 20) (3 / 20))) "end"
          .southEast |>.named "endWord" ]
    insets := [nearRight]
    play :=
      [ beat "start" "Two disks overlap. This point lies in both."
          [ together [fadeIn "lens", fadeIn "walker"], wait (4 / 5), fadeOut "lens" ],
        beat "turnB" "Turn the right disk clockwise by a fifth. Call this move $b$. The point is close \
            to the center, so it moves only a little."
          ([together [fadeIn "glass", fadeIn "factor", fadeIn "signB", fadeIn "home",
              fadeIn "homeWord"]] ++ playAll 0 [0] 2),
        beat "again" "Turn it again. The point is still in both disks, but only just: the left \
            rim is very near."
          (playAll 0 [1]),
        beat "turnA" "Turn the left disk by a fifth. Call this move $a$. The point swings out of the \
            right disk."
          (fadeIn "signA" :: playAll 1 [2] 2),
        beat "idle" "Now $b$ does nothing to the point: it lies outside the right disk."
          (playAll 2 [3] 2 ++ [create "reach"]),
        beat "around" "Four more turns of the left disk bring it back to where the first $a$ picked \
            it up."
          (fadeOut "reach" :: playAll 3 [4, 5, 6, 7] 1),
        beat "home" "Three more turns of the right disk, five in all that carried the point, and it \
            is home."
          (playAll 4 [8, 9, 10] 1),
        beat "word" "Moves in a row, played from left to right, are a word. This word brings the point \
            home."
          [together [fadeIn "brace", fadeIn "wordName"]],
        beat "other" "The same word played on another point. Here every $a$ does nothing, and the point ends \
            somewhere else."
          ([ allIn showTime (["glass", "factor", "brace", "wordName", "home",
              "homeWord", "walker"].map fadeOut ++
              acting.flatMap fun i => [fadeOut s!"stop{i}", fadeOut s!"arc{i}"]),
            together [fadeIn "otherStart", fadeIn "other", fadeIn "startWord",
              fadeIn "rowPoint", fadeIn "rowOther"], wait (1 / 2) ] ++
            replayAll 5 [0, 1] ++ replayAll 6 [2] ++ replayAll 7 [3] ++
            replayAll 8 [4, 5, 6, 7] ++ replayAll 9 [8, 9, 10] ++ [fadeIn "endWord"]) ] }

end TDCSGFigures.Films.TwoDisks

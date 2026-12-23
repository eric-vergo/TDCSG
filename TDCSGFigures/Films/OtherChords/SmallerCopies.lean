/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.OtherChords.Common

/-!
# The film "Smaller and smaller copies"

For order 8, words carry the point `p` on the rim of the left disk to the points
`q k = p + 4 i (√2 - 1)^(k+1)` of the chord. A box beside the disks enlarges the neighborhood of `p`.
There `q k` stands `4 (√2 - 1)^k` above the image of `p`. A further enlargement by `√2 + 1` carries
each point to the place where the one before it stood.

The points, the turns when they end, the box and the enlargement are exact at every time: between two
steps the scale of the box goes from `(√2 + 1)^n` to `(√2 + 1)^(n+1)` along the straight line, and
that of every point with it. The radius of the disks is rounded to less than `2⁻²³`.

## Main definitions

* `zoomScale`: the scale of the box.
* `smallerCopies`: the film.
-/

namespace TDCSGFigures.Films.OtherChords

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Early TDCSGFigures.Examples

/-- The point `p` on the rim of the left disk, where the chord begins. -/
def tip : Pt8 := eight.start

/-- The radius of the disks, rounded. -/
def radius8 : Rat := rootNear eight.radiusSq

/-- The disks as they are, without scaling. -/
def plain : Scaled := ⟨(0, 1 / 4), 1⟩

/-- The word of four letters that carries `p` to `q 0`. -/
def fourLetters : List Letter := [.b, .b, .a, .b]

/-- The word of 24 letters that carries `p` to `q 1`: that of piece 1 of the chord. -/
def longWord : List Letter := eight.word 0

/-! ### The box -/

/-- The lower left and the upper right corner of the box. -/
def boxCorners : (Rat × Rat) × (Rat × Rat) := ((147 / 50, -41 / 20), (19 / 4, 27 / 10))

/-- The place of `p` in the box. -/
def boxTip : Rat × Rat := (39 / 10, -17 / 10)

/-- The number `(√2 + 1)^n`. -/
def growth (n : Nat) : Num8 := n.repeat (· * ⟨1, 1⟩) (n8 1)

/-- The scale of the box at the value `z`: `(√2 + 1)^(z + 1)` for a whole number `z`, and on the
straight line between two of these. -/
def zoomScale (z : Rat) : Num8 :=
  let n := z.floor.toNat
  growth (n + 1) * (n8 1 + n8 (z - n) * ⟨0, 1⟩)

/-- The height above `p` of the point `q k` in the box at the value `z`. -/
def shownHeight (k : Nat) (z : Rat) : Num8 := zoomScale z * copyHeight k

/-- The place of a height above `p` in the box. -/
def boxPlace (h : Num8) : Pt8 := (n8 boxTip.1, n8 boxTip.2 + h)

/-- The frame of the box as a path. -/
def boxOutline : Path (Coord Num8) :=
  let (lo, hi) := boxCorners
  .rect (.pt (at_ lo.1 lo.2)) (.pt (at_ hi.1 hi.2))

/-- The place in the box of the point `w` of the plane at the value `z`. -/
def boxImage (z : Rat) (w : Pt8) : Pt8 :=
  vadd (at_ boxTip.1 boxTip.2) (vsmul (zoomScale z) (vsub w tip))

/-- The ends of the mark at `k` eighths of the rim of the left disk, as `rimMarks` draws it. -/
def markEnds (k : Nat) : Pt8 × Pt8 :=
  let at' := fun (e : Rat) =>
    vadd (at_ (-1) 0) (vsmul (n8 e) (((Scalar.unit? ((k : Rat) / 8)).getD (at_ 0 0) : Pt8)))
  (at' (radius8 - 11 / 100), at' radius8)

/-- The marks of the rim that the box meets: at its right and near `p`. -/
def boxMarks : List Nat := [0, 7]

/-- What the box shows at the value `z` of the rim of the left disk, with its marks and the point
`p` on it. -/
def boxRim (z : Rat) : List (Elem Num8) :=
  let image := boxImage z
  let marks := boxMarks.map fun k =>
    Picture.segment (.pt (image (markEnds k).1)) (.pt (image (markEnds k).2)) |>.width (8 / 5)
      |>.stroke (ink leftRole)
  [ scope ((disk (.pt (image (at_ (-1) 0))) (zoomScale z * n8 radius8) |>.stroke (ink leftRole)) ::
      marks) |>.clip boxOutline,
    marker (boxPlace (n8 0)) .circle 7 .ink ]

/-- The rings of the box at the heights `4 (√2 - 1)^j`, where the points stand whenever the
enlargement rests. -/
def boxRings : List (Elem Num8) :=
  (List.range 4).map fun j => marker (boxPlace (shownHeight j 0)) .circle 12 .page |>.stroke .faint
    |>.width 1

/-- The part of the disks that the box shows at the value `z`, with two lines to the box. -/
def boxSource (z : Rat) : List (Elem Num8) :=
  let s := zoomScale z
  let (lo, hi) := boxCorners
  let back := fun (p : Rat × Rat) =>
    vadd (plain.at8 tip) (Scalar.ofRat (p.1 - boxTip.1) / s, Scalar.ofRat (p.2 - boxTip.2) / s)
  let line := fun (a b : Pt8) => Picture.segment (.pt a) (.pt b) |>.faint |>.width fineLine
  [ draw (Path.rect (.pt (back lo)) (.pt (back hi))) |>.stroke .faint |>.width fineLine,
    line (back (hi.1, lo.2)) (at_ lo.1 lo.2), line (back hi) (at_ lo.1 hi.2) ]

/-- The mark of a place of the point. -/
def place8 (p : Pt8) : Elem Num8 := marker p .circle 7 (ink focusRole)

/-- How far the point `q k` moves in the box when it goes from the enlargement `n` to `n + 1`. -/
def boxMove (k n : Nat) : Pt8 := (n8 0, shownHeight k (n + 1 : Nat) - shownHeight k n)

/-- The enlargement at which the name of `q k` comes in: the point is then at the third ring. -/
def nameEnters (k : Nat) : Nat := k - 2

/-- How many points the box follows. -/
def followedPoints : Nat := 13

/-- The words for the enlargement of the box after `n` steps, rounded. -/
def growthWords (n : Nat) : String :=
  let g := rough (growth (n + 1))
  if g < 10 then s!"enlarged ${(g * 10 + 1 / 2).floor / 10}.{(g * 10 + 1 / 2).floor % 10}\\times$"
  else s!"enlarged ${(g + 1 / 2).floor}\\times$"

/-! ### The film -/

/-- The frame of the film. -/
def copiesFrame : Scene.Frame := { center := (0, 1 / 10), height := 57 / 10, aspect := 4 / 3 }

/-- Where the view goes when the box comes in: the box is to the right of the frame at the start. -/
def besideBox : Rat × Rat := (1, 1 / 10)

/-- The row of the letters. -/
def copiesTape : Rat × Rat := (0, -21 / 10)

/-- Where the name of `q 0` is while the trail of the point is there: this far from its place on the
left of the point. -/
def aboveTrail : Pt8 := at_ (11 / 50) (3 / 10)

/-- The next enlargement, from the number `n` to `n + 1`, in the time `d`: the points slide up, all at
the rate of the number `zoom`, and the highest one leaves. -/
def zoomStep (n : Nat) (d : Rat) : Clip Num8 :=
  seq
    [ together
        ([ set "zoom" ((n + 1 : Nat) : Rat) |>.during d,
          seq [fadeOut s!"times{n}" |>.during (d / 2), fadeIn s!"times{n + 1}" |>.during (d / 2)],
          fadeOut s!"point{n}" |>.during (d / 5), fadeOut s!"name{n}" |>.during (d / 5) ] ++
        ((List.range followedPoints).drop n).flatMap fun k =>
          let slides := fun (name : String) => slide name (boxMove k n) |>.during d
          slides s!"point{k}" :: if nameEnters k ≤ n then [slides s!"name{k}"] else []),
      fadeIn s!"name{n + 3}" |>.during (3 / 10) ]

/-- What follows the enlargement `zoom` of the box, which comes in with `box`. -/
def copiesDerived : List ((String → Rat) → Elem Num8) :=
  [fun v => showing (v "box") (boxSource (v "zoom") ++ boxRim (v "zoom"))]

/-- The way of the point `p` under the letter number `j` of the short word: an arc. -/
def shortArc (j : Nat) : Elem Num8 :=
  let p := (eight.path fourLetters tip).getD j tip
  let l := fourLetters.getD j .a
  draw (Path.start (.pt (plain.at8 p)) |>.arcBy (.pt (plain.at8 (letterCenter l))) (letterTurn l))
    |>.stroke (ink focusRole) |>.width 2

/-- The names of the ways. -/
def arcNames : List String := (List.range 4).map (s!"arc{·}")

/-- **Smaller and smaller copies.** -/
def smallerCopies : Scene Num8 := withPoster (name := "zoom")
  { title := "Smaller and smaller copies"
    description := "Two overlapping disks, for turns by an eighth. A point on the rim of the left \
      disk is carried straight up by four turns, and by a longer word to a place above it that is \
      nearer. More such places crowd down to the point. A tall box beside the disks enlarges them. \
      At each further enlargement every place moves up to where the one above it was, so that the \
      picture of the places stays the same."
    width := filmWidth
    frame := copiesFrame
    trackers := [("box", 0), ("zoom", 0)]
    stage :=
      [ Picture.segment (.pt (plain.at8 tip)) (.pt (plain.at8 (copy 0))) |>.faint |>.width fineLine
          |>.named "line" ] ++
      turningDisks plain radius8 ++
      (List.range 5).map (fun k => place8 (plain.at8 (copy k)) |>.named s!"place{k}") ++
      [ marker (plain.at8 tip) .circle 7 .ink |>.named "start",
        tag (vadd (plain.at8 tip) (at_ (1 / 20) (-9 / 50))) "$p^*$" .north |>.named "startName" ] ++ (List.range 4).map (fun j => shortArc j |>.named s!"arc{j}") ++
      [ point (plain.at8 tip) |>.named "walker", point (plain.at8 tip) |>.named "runner" ] ++
      wordTape "letter" fourLetters copiesTape (1 / 2) ++
      [ tapeBar fourLetters copiesTape (1 / 2) |>.named "bar",
        tag (at_ (1 / 20) (-21 / 10)) s!"${powersTex longWord}$" |>.named "long" ] ++
      (List.range 2).map (fun k =>
        tag (vadd (vadd (plain.at8 (copy k)) (at_ (-7 / 50) 0)) (if k = 0 then aboveTrail else at_ 0 0))
          s!"$q_{k}$" .east |>.named s!"placeName{k}") ++
      (List.range 7).map (fun n =>
        tag (at_ (77 / 20) (-9 / 4)) (growthWords n) .center (ink quietRole) |>.named s!"times{n}") ++
      [ scope ([Picture.segment (.pt (boxPlace (n8 0))) (.pt (boxPlace (n8 (22 / 5)))) |>.faint
            |>.width fineLine] ++ boxRings) |>.named "rings",
        draw boxOutline |>.stroke .faint |>.width 1 |>.named "frame",
        tag (vadd (boxPlace (n8 0)) (at_ (3 / 25) (-3 / 25))) "$p^*$" .west |>.named "boxName" ] ++
      (List.range followedPoints).map (fun k =>
        place8 (boxPlace (shownHeight k 0)) |>.named s!"point{k}") ++
      (List.range 9).map (fun k =>
        tag (vadd (boxPlace (shownHeight k (nameEnters k : Nat))) (at_ (-11 / 50) 0)) s!"$q_{k}$" .east
          |>.named s!"name{k}")
    derived := copiesDerived.map tracking
    play :=
      [ beat "first" "Eighths again. Four turns carry the point $p^*$ on the rim straight up, to \
            $q_0$."
          ([ allIn showTime ([fadeIn "walker", fadeIn "bar"] ++
              (List.range 4).map fun j => fadeIn s!"letter{j}") ] ++
            ((playWord plain "walker" "bar" fourLetters (1 / 2) (4 / 5)).zip arcNames).map
              (fun (c, arc) => together [c, create arc |>.during (4 / 5)]) ++
            [ allIn showTime [appear "place0", fadeIn "line", fadeIn "placeName0"] ]),
        beat "second" "A word of 24 turns carries it to $q_1$, only 0.414 times as far from $p^*$."
          ([ allIn showTime ([fadeOut "walker", fadeOut "bar",
                slide "placeName0" (vneg aboveTrail), fadeIn "runner", fadeIn "long"] ++
              arcNames.map fadeOut ++ (List.range 4).map fun j => fadeOut s!"letter{j}") ] ++
            longWord.map (turnClip plain "runner" · (1 / 5)) ++
            [ allIn showTime [appear "place1", fadeIn "placeName1", fadeOut "runner",
                fadeOut "long"] ]),
        beat "more" "Other words reach $q_2$, $q_3$ and so on, each 0.414 times as far as the one \
            before. The box enlarges them."
          [ lagged (1 / 2) ((List.range 3).map fun k => fadeIn s!"place{k + 2}"),
            lookAt besideBox copiesFrame.height,
            allIn showTime (set "box" 1 :: (["times0", "rings", "frame", "boxName", "name0", "name1", "name2"] ++
              (List.range followedPoints).map (s!"point{·}")).map fadeIn) ],
        beat "zoom" "Enlarge by $\\sqrt2 + 1$ more: $q_1$ is now where $q_0$ was, and $q_2$ where \
            $q_1$ was."
          [ together [fadeOut "placeName1", zoomStep 0 (12 / 5)] ],
        beat "again" "Enlarge again and again: the picture of these points stays the same."
          ((List.range 3).flatMap fun n => [zoomStep (n + 1) (9 / 5), wait (1 / 2)]),
        beat "last" "There is no last point. So $p^*$ has infinitely many places, and they crowd \
            together at $p^*$ itself."
          ((List.range 2).flatMap fun n => [zoomStep (n + 4) (9 / 5), wait (1 / 2)]) ] }

end TDCSGFigures.Films.OtherChords

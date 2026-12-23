/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Centers
import TDCSGFigures.Films.Style

/-!
# The film "Near is not enough"

Six walks of unit steps from the start, forward and backward in turn, each with its five counters. The
counts grow, and the ends of the walks come nearer to the start on one line, each `1/φ ≈ 0.618`
times as far as the one before. The last two steps put the six places and their names side by side,
and enlarge the neighborhood of the start by `φ⁵ ≈ 11`: the picture is the same, with larger counts.

The first six labels are `nearLabels`, and the rule `nₖ₊₂ = nₖ - nₖ₊₁` gives the others. All places and
steps are exact. While the picture is enlarged, the factor between two powers of `φ` is a choice of the
drawing.

## Main definitions

* `labelAt`: the label number `k`.
* `nearIsNotEnough`: the film.
-/

namespace TDCSGFigures.Films.Centers

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples

/-! ### The labels and their walks -/

/-- The difference of two labels. -/
def labelSub (n m : Label) : Label := (n.toList.zipWith (· - ·) m.toList).toArray

/-- The labels number `k` and `k + 1` by the rule `nₖ₊₂ = nₖ - nₖ₊₁`. -/
def labelPair : Nat → Label × Label
  | 0 => (#[0, 1, -1, -1, 1], #[2, -1, 0, 0, -1])
  | k + 1 => let (n, m) := labelPair k; (m, labelSub n m)

/-- The label number `k`. -/
def labelAt (k : Nat) : Label := (labelPair k).1

/-- The first six are the labels of the examples, and the others continue the places: each place is
`1/φ` times the one before. -/
theorem labelAt_spec :
    (List.range 6).map labelAt = nearLabels ∧
      (List.range 18).all (fun k => weight (labelAt k) == 0 &&
        proj (labelAt (k + 1)) == phiInv * proj (labelAt k)) = true := by
  decide +kernel

/-- The place of the label number `k`. -/
def nearPlace (k : Nat) : Pt := (proj (labelAt k)).toReal

/-- The labels that the walk number `k` meets. -/
def nearWalk (k : Nat) : List Label := walkFrom zeroLabel (nearPaths.getD k [])

/-- The time in which the walk number `k` is drawn. -/
def walkTime (k : Nat) : Rat := [18 / 5, 3, 4, 9 / 2, 11 / 2, 7].getD k 1

/-! ### The objects -/

/-- The place of the counter number `j`. -/
def nearCounter (j : Nat) : Pt := spot (-17 / 20 + j * 11 / 25) (31 / 20)

/-- A small mark of a center that the walk meets: a dot for a left center, a square for a right one. -/
def smallCenter (n : Label) : Elem Num :=
  let left := weight n == 0
  marker (proj n).toReal (if left then .circle else .rect) (11 / 2)
    (ink (if left then leftRole else rightRole))

/-- The label that the walk number `k` has reached after `t` steps. -/
def reached (k : Nat) (t : Rat) : Label :=
  let w := nearWalk k
  w.getD (min t.floor.toNat (w.length - 1)) zeroLabel

/-- The number of the walk that is shown, for the value `k` of its tracker. -/
def walkNumber (k : Rat) : Nat := k.floor.toNat

/-- The marks of the centers that the walk has met, and the counters there: `k` is the number of the
walk, `t` the number of its steps so far, and `marks` and `counts` are opacities. -/
def countersNow (v : String → Rat) : Elem Num :=
  let n := reached (walkNumber (v "k")) (v "t")
  showing (v "counts") ((List.range 5).map fun j =>
    tag (nearCounter j) s!"${n.getD j 0}$" .base |>.textSize 17)

/-- The words beside the counters: the number of steps so far. -/
def stepsNow (v : String → Rat) : Elem Num :=
  let t := v "t" |>.floor
  showing (v "counts")
    [tag (spot (33 / 20) (31 / 20)) (if t == 1 then "$1$ step" else s!"${t}$ steps") .baseWest]

/-- The walk number `k` as one line, and its marks. -/
def walkStage (k : Nat) : List (Elem Num) :=
  let w := nearWalk k
  [ polyline (w.map fun n => .pt (proj n).toReal) |>.width (8 / 5) |>.join .round
      |>.named s!"path{k}",
    point middle |>.named s!"pen{k}",
    scope (w.tail.map smallCenter) |>.named s!"marks{k}" ]

/-- The distances of the six places from the start, to three places. -/
def distanceWords : List String := ["2.236", "1.382", "0.854", "0.528", "0.326", "0.202"]

/-- The end of the walk number `k`: a ring around its place, and the distance under it. -/
def endStage (k : Nat) : List (Elem Num) :=
  let p := nearPlace k
  [ leftCenter p |>.named s!"place{k}",
    node s!"ring{k}" "" |>.pos (.pt p) |>.shape .circle |>.innerSep 0 |>.minSize 16 16
      |>.stroke (ink focusRole) |>.width (5 / 2),
    tag (spot (33 / 20) (127 / 100)) s!"distance ${distanceWords.getD k ""}$" .baseWest
      (ink focusRole) |>.named s!"distance{k}" ]

/-! ### The places side by side -/

/-- The place of the start while the places are shown side by side. It leaves room for the labels. -/
def sideStart : Rat × Rat := (-17 / 20, -7 / 10)

/-- The golden ratio as a number of the film. -/
def golden : Num := ofSqrt5 phi

/-- `φᵏ` for a whole number `k`. Between two whole numbers a quadratic whose slope is
nearly the same on both sides of a whole number. -/
def goldenPower (k : Rat) : Num :=
  let m := k.floor.toNat
  let f := k - m
  let p := (List.replicate m golden).foldl (· * ·) (num 1)
  if f == 0 then p else
    let g := golden - num 1
    -- `1 + a f + b f²` has at `f = 1` the value `φ` and nearly `φ` times its slope at `0`
    let a : Rat := (47214 : Rat) / 100000
    p * (num 1 + num (a * f) + (g - num a) * num (f * f))

/-- The distance from the start to the place of the label number `k`, enlarged by `φᵘ`. -/
def shownDistance (u : Rat) (k : Nat) : Num := goldenPower u * (nearPlace k).1

/-- The part between `0` and `1` of the rational number. -/
def unitPart (q : Rat) : Rat := max 0 (min 1 q)

/-- A label as a formula. -/
def nearText (n : Label) : String := "$(" ++ ",".intercalate (n.toList.map toString) ++ ")$"

/-- The label number `k` on its stem, when the picture is enlarged by `φᵘ` and the start is at `o`: the
six labels from the number `u` on have a stem, of the opacity `stems`, and those beyond them are
small dots, of the opacity `more`. -/
def stem (o : Pt) (u stems more : Rat) (k : Nat) : List (Elem Num) :=
  let row := (k : Rat) - u
  if row ≤ -1 || 9 ≤ row then [] else
    let p := vadd o (shownDistance u k, num 0)
    let named := unitPart (6 - row)
    let shown := stems * unitPart (row + 1) * named
    let top := vadd p (spot 0 (2 / 5 + row * 37 / 100))
    (if shown == 0 then [] else [ showing shown
      [ segment (.pt p) (.pt top) |>.faint |>.width 1,
        tag (vadd top (spot (1 / 25) 0)) (nearText (labelAt k)) .west ] ]) ++
    [ showing (unitPart (row + 1) * unitPart (9 - row) * (named + (1 - named) * more))
        [marker p .circle (4 + 4 * named) (ink leftRole)] ]

/-- The radius of the small circle about the start, as it is on the screen. -/
def smallRadius : Rat := 33 / 125

/-- The places side by side, enlarged by `φᵘ` for the tracked value `u`. The tracked value `aside`
takes the line from the place where the walks are drawn to `sideStart`. -/
def sideBySide (v : String → Rat) : Elem Num :=
  let o := spot (v "aside" * sideStart.1) (v "aside" * sideStart.2)
  showing (v "row")
    ([ segment (.pt (vadd o (spot (-1 / 4) 0))) (.pt (vadd o (spot 5 0))) |>.faint |>.width 1,
      segment (.pt (vadd o (spot 0 (-1 / 10)))) (.pt (vadd o (spot 0 (1 / 10)))) |>.width (3 / 2),
      tag (vadd o (spot 0 (-3 / 10))) "start" .north ] ++
      ((List.range 18).reverse.flatMap (stem o (v "u") (v "stems") (v "circle"))) ++
      [ showing (v "circle") [disk (.pt o) (num smallRadius)
          |>.stroke (ink windowRole) |>.width 2] ])

/-! ### The film -/

/-- The walk number `k`: it is drawn from the start while the counters run, and its end gets a
ring. The walk before it leaves, and its end stays as a dot. -/
def walkClip (k : Nat) : Clip Num :=
  let steps : Rat := (nearWalk k).length - 1
  seq ((if k = 0 then [] else
      [ allIn (1 / 2) [fadeOut s!"path{k - 1}", fadeOut s!"marks{k - 1}", fadeOut s!"ring{k - 1}",
          fadeOut s!"distance{k - 1}", set "counts" 0],
        together [set "k" k, set "t" 0] |>.during (1 / 20),
        allIn (3 / 10) [set "counts" 1] ]) ++
    [ fadeIn s!"pen{k}" |>.during (3 / 10),
      together [ create s!"path{k}" |>.during (walkTime k) |>.rate .linear,
        along s!"pen{k}" s!"path{k}" |>.during (walkTime k) |>.rate .linear,
        set "t" steps |>.during (walkTime k) |>.rate .linear ],
      allIn (2 / 5) [fadeOut s!"pen{k}", fadeIn s!"marks{k}", fadeIn s!"place{k}", fadeIn s!"ring{k}",
        fadeIn s!"distance{k}"] ])

/-- The frame of the film. -/
def nearFrame : Scene.Frame := { center := (97 / 100, 2 / 5), height := 31 / 10, aspect := 43 / 31 }

/-- **Near is not enough.** -/
def nearIsNotEnough : Scene Num := withPoster (name := "row")
  { title := "Near is not enough"
    description := "Six walks of unit steps from one start, drawn one after the other, with 4, 4, 8, \
      12, 20 and 32 steps. Five counters grow, up to 10 and -8, while the ends of the walks come nearer \
      and nearer to the start along one line. At the end the six places stand side by side with \
      their counts, and enlarging the picture about eleven times shows six more in the same \
      arrangement."
    width := filmWidth
    frame := nearFrame
    trackers := [("k", 0), ("t", 0), ("counts", 0), ("row", 0), ("aside", 0), ("stems", 0),
      ("u", 0), ("circle", 0)]
    stage :=
      [ segment (.pt (spot (-11 / 10) 0)) (.pt (spot 3 0)) |>.faint |>.width 1 |>.named "axis" ] ++
      (List.range 6).flatMap walkStage ++ (List.range 6).flatMap endStage ++
      [ leftCenter middle |>.named "start",
        tag (spot 0 (-3 / 25)) "start" .north (ink leftRole) |>.halo |>.named "startWord" ] ++
      (List.range 5).map fun j =>
        tag (vadd (nearCounter j) (spot 0 (1 / 4))) s!"$n_{j}$" .base (ink quietRole)
          |>.named s!"head{j}"
    derived := [countersNow, stepsNow, sideBySide].map tracking
    play :=
      [ beat "four" "Four steps from the start. The five counts say where we are: 2.236 away."
          [ allIn showTime (["axis", "start", "startWord"].map fadeIn ++
              (List.range 5).map (fun j => fadeIn s!"head{j}") ++ [set "counts" 1]),
            walkClip 0 ],
        beat "nearer" "Other counts, a nearer place: 0.618 times as far as before."
          [ fadeOut "startWord" |>.during (3 / 10), walkClip 1 ],
        beat "eight" "Eight steps, larger counts, and again 0.618 times as far." [walkClip 2],
        beat "twelve" "Twelve steps. The counts grow, and the place comes nearer." [walkClip 3],
        beat "twenty" "Twenty steps, to a place at distance 0.326." [walkClip 4],
        beat "many" "Thirty-two steps. One counter is at 10, and the place is only 0.202 from the \
            start."
          [walkClip 5],
        beat "row" "The six places side by side. From right to left the counts grow."
          [ allIn showTime (["path5", "marks5", "ring5", "distance5", "axis", "start"].map fadeOut ++
              (List.range 6).map (fun k => fadeOut s!"place{k}") ++
              (List.range 5).map (fun j => fadeOut s!"head{j}") ++
              [set "counts" 0, set "row" 1]),
            set "aside" 1 |>.during 1, allIn showTime [set "stems" 1] ],
        beat "circle" "This small circle about the start holds one of the six already. The smaller dots are the places \
            that come next."
          [allIn showTime [set "circle" 1]],
        beat "closer" "Take a circle about eleven times smaller, and enlarge it. The picture is the same, \
            with larger counts."
          [set "u" 5 |>.during 6],
        beat "end" "So a small circle has room for counts as large as you like. Nearness alone does \
            not stop them."
          [set "u" 8 |>.during 4] ] }

end TDCSGFigures.Films.Centers

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Early
import TDCSGFigures.Data.PartTwo
import TDCSGFigures.Data.Turns
import TDCSGFigures.Data.Window

/-!
# The two running examples of the finite half

Two components of the center graph at the radius `r = 2.13`, below the critical radius
`√(3 + φ) ≈ 2.149`, are followed through the finite half of the proof.

* **The short walk**, at the window centre `x = 93/100` (the point `z = 2x - 1 = 0.86`): 6 labels,
  `0`, `e₀` and `e₀ - eₖ` for `k = 1, 2, 3, 4`. The label `e₀` is joined to the five others, and
  these are leaves. The word `b b a a a a a b b b` visits all six labels and returns `z` to its
  place, and every letter acts. The two edges at `e₀ - e₂` and `e₀ - e₃` cross the good level `-1`
  of the coordinates `2` and `3`.
* **The long walk**, at `x = 1/5` (the point `z = -0.6`): 131 labels, at most 23 steps from `0`.
  Exactly two edges cross a good level, the level `-5` of the coordinates `2` and `3`, and both
  crossings are 14 steps from `0`. One leads into the leaf `(0, 3, -5, 4, -2)`.

The component at `r = 2.14`, `x = 7/100` is recorded too (`narrow_component` and what follows it).
It also has 6 labels, and the phase of its good level `0` clears the bound by less than `1/50000`,
too little to draw.

Everything is decided exactly in `ℚ(√5)` and `ℤ[ζ₅]`, with the definitions that the figures draw
from (`TDCSGFigures.inWindow`, `TDCSGFigures.isGoodLevel`), and the kernel evaluates every
statement (`decide +kernel`). The longer searches are evaluated with the window test in integers
(`TDCSGFigures.windowTest`), which `inWindow_radiusSq` proves equal to `inWindow`.

This library does not import Mathlib. The library `TDCSGExamples` does, and proves there that these
definitions agree with `TDCSG.Five.InWindow`, `TDCSG.Five.IsGoodLevel`, `TDCSG.Five.centerGraph` and
`TDCSG.applyWord`, and states the examples in those terms.
-/

namespace TDCSGFigures.Examples

open PILean.Exact TDCSGFigures TDCSGFigures.Early

/-! ### Walks in the center graph -/

/-- The neighbours of the label `n` in the graph with the window `win`: the labels `n + eⱼ` (weight
zero) or `n - eⱼ` (weight one) in the window, if `n` is in it. -/
def neighboursIn (win : Label → Bool) (n : Label) : List Label :=
  if win n then
    ((List.range 5).map fun j => shift n j (if weight n == 0 then 1 else -1)).filter win
  else []

/-- The neighbours of the label `n` in the center graph at squared radius `r2` and window centre
`x`. -/
def neighbours (r2 : QSqrt5) (x : Rat) : Label → List Label := neighboursIn (inWindow r2 x)

/-- The members of `ms` that are not in `seen`, each once, in order. -/
def fresh (seen ms : List Label) : List Label :=
  ms.foldl (fun acc m => if seen.contains m || acc.contains m then acc else acc ++ [m]) []

/-- The layers of a breadth-first search in the graph with the window `win`, from the layer
`current` on, `previous` being the layer before it; `none` if `fuel` layers do not exhaust the search. A neighbour of a label at distance
`d` is at distance `d - 1` or `d + 1`, since an edge changes the weight; so a neighbour that is
not in the previous layer is new. -/
def layersFrom (win : Label → Bool) :
    (fuel : Nat) → (previous current : List Label) → Option (List (List Label))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, previous, current =>
    (layersFrom win fuel current (fresh previous (current.flatMap (neighboursIn win)))).map
      (current :: ·)

/-- The labels of the component of `0` in the center graph, by their distance from `0`. -/
def layers (r2 : QSqrt5) (x : Rat) (fuel : Nat := 64) : Option (List (List Label)) :=
  layersFrom (inWindow r2 x) fuel [] [zeroLabel]

/-- The edges among `labels` in the graph with the window `win`, each as its end `n` of weight zero
and the index `j` of its other end `n + eⱼ`. -/
def edgesIn (win : Label → Bool) (labels : List Label) : List (Label × Nat) :=
  labels.flatMap fun n =>
    if weight n == 0 && win n then ((List.range 5).filter fun j => win (shift n j 1)).map (n, ·)
    else []

/-- The edges of the center graph among `labels`. -/
def edges (r2 : QSqrt5) (x : Rat) (labels : List Label) : List (Label × Nat) :=
  edgesIn (inWindow r2 x) labels

/-- The edges among `labels` that cross a good level: `n — n + eⱼ` with `nⱼ` a good level. -/
def goodCrossings (r2 : QSqrt5) (x : Rat) (labels : List Label) : List (Label × Nat) :=
  (edges r2 x labels).filter fun (n, j) => isGoodLevel r2 x j (n.getD j 0) == some true

/-- The margin `(r/2)² - |P(n) - x|²` of the label `n` against the window: positive inside,
negative outside. -/
def windowMargin (r2 : QSqrt5) (x : Rat) (n : Label) : QSqrt5 :=
  let q : Int := x.den
  (r2 * rat (1 / 4)) -
    (Zeta5.ofInt q * proj n - Zeta5.ofInt x.num).normSq * rat (1 / ((q * q : Int) : Rat))

/-! ### Midpoints and levels -/

/-- The absolute value in `ℚ(√5)`. -/
def absQ (t : QSqrt5) : QSqrt5 := if QSqrt.lt t (rat 0) then rat 0 - t else t

/-- The place nearest to `0` among the places `phase x j m + L k`, `k ∈ ℤ`. After a turn by
`ζ⁻ʲ` and a shift by `x`, the midpoint of an edge from level `m` to level `m + 1` of the
coordinate `j` has one of these places as its real part. -/
def nearestPlace (x : Rat) (j : Nat) (m : Int) : Option QSqrt5 := do
  let a := phase x j m
  let k ← floorQ (a * ⟨0, 2 / 5⟩ + rat (1 / 2))
  return a - period * rat k

/-- By how much the level `m` of the coordinate `j` is good: the distance of its nearest place from
`0`, less `L/2 - η`. The level is good exactly when this is positive. -/
def goodMargin (r2 : QSqrt5) (x : Rat) (j : Nat) (m : Int) : Option QSqrt5 :=
  (nearestPlace x j m).map fun t => absQ t - (period * rat (1 / 2) - margin r2)

/-- The good level at most `lo` and the good level at least `hi` that are nearest to them, within
`reach` levels. -/
def wallsBeyond (r2 : QSqrt5) (x : Rat) (j : Nat) (lo hi : Int) (reach : Nat) :
    Option Int × Option Int :=
  let good := fun m => isGoodLevel r2 x j m == some true
  (((List.range reach).map fun (i : Nat) => lo - (i : Int)).find? good,
    ((List.range reach).map fun (i : Nat) => hi + (i : Int)).find? good)

/-! ### A word as a walk of centers -/

/-- A frame `(n, j)`: `n` labels the current left center and `n + eⱼ` the current right one. -/
abbrev Frame := Label × Nat

/-- The label of the center that the letter turns about. -/
def pivot (l : Letter) (f : Frame) : Label :=
  match l with
  | .a | .aInv => f.1
  | .b | .bInv => shift f.1 f.2 1

/-- The frame after the letter, if its center is in the window; the same frame otherwise. -/
def stepFrame (r2 : QSqrt5) (x : Rat) (l : Letter) (f : Frame) : Frame :=
  if inWindow r2 x (pivot l f) then
    let j := match l with
      | .a | .b => (f.2 + 1) % 5
      | .aInv | .bInv => (f.2 + 4) % 5
    match l with
    | .a | .aInv => (f.1, j)
    | .b | .bInv => (shift (shift f.1 f.2 1) j (-1), j)
  else f

/-- The frames after `0, 1, …, |w|` letters. -/
def frames (r2 : QSqrt5) (x : Rat) (w : List Letter) : List Frame :=
  w.scanl (fun f l => stepFrame r2 x l f) (zeroLabel, 0)

/-- The point `y = 2 (x - P(n)) ζ⁻ʲ - 1` of the orbit of `2x - 1` that the frame describes. -/
def pointOf (x : Rat) (f : Frame) : ZetaFrac :=
  let q : Int := x.den
  ⟨Zeta5.ofInt 2 * (Zeta5.ofInt x.num - Zeta5.ofInt q * proj f.1) * zeta ((5 - f.2) % 5) -
    Zeta5.ofInt q, x.den⟩

/-- Whether the letter does to the point of the frame what it does to the frame: the point lies in
the letter's closed disk exactly when the letter's center is in the window, it is then turned
about the center of the disk by the letter's turn, and it stays otherwise. -/
def stepAgrees (r2 : QSqrt5) (x : Rat) (l : Letter) (f : Frame) : Bool :=
  let y := pointOf x f
  let c := ZetaFrac.ofZeta l.centre
  let acts := inWindow r2 x (pivot l f)
  acts == QSqrt.le (y - c).normSq r2 &&
    (pointOf x (stepFrame r2 x l f)).same (if acts then ZetaFrac.turnAbout c l.turn y else y)

/-- The points of the two disks that the labels `labels` describe: for each label the five points
`c + 2 (x - P(n)) ζ⁻ʲ`, with `c = -1` for weight zero and `c = 1` for weight one, each point once.
They are given by their numerators over the denominator of `x`. -/
def orbitNumerators (x : Rat) (labels : List Label) : List Zeta5 :=
  let q : Int := x.den
  (labels.flatMap fun n => (List.range 5).map fun j =>
    Zeta5.ofInt 2 * (Zeta5.ofInt x.num - Zeta5.ofInt q * proj n) * zeta j +
      Zeta5.ofInt (if weight n == 0 then -q else q)).foldl
    (fun acc y => if acc.contains y then acc else acc ++ [y]) []

/-! ### The radius of both examples -/

/-- `r = 2.13`. -/
def radius : Rat := 213 / 100

/-- `r²`. -/
def radiusSq : QSqrt5 := rat (radius * radius)

/-- The window test at this radius, in integers. -/
theorem inWindow_radiusSq (x : Rat) :
    inWindow radiusSq x = windowTest 45369 10000 x.num x.den := by
  funext n
  rw [show radiusSq = rat (((45369 : Int) : Rat) / ((10000 : Int) : Rat)) by decide +kernel]
  exact inWindow_rat _ (by decide) x n

/-- The radius lies between the least radius `4 - √(15 - 7φ) ≈ 2.083` at which an edge can cross a
good level (`r² - 8r + 7φ + 1 < 0` and `r < 4`) and the critical radius (`r² < 3 + φ`). -/
theorem radius_range :
    QSqrt.lt (radiusSq - rat (8 * radius) + phi * rat 7 + rat 1) (rat 0) = true ∧
      radius < 4 ∧ QSqrt.lt radiusSq threePlusPhi = true := by
  decide +kernel

/-- The margin of the lens estimate at this radius: `η = √5/32 - 10369/160000`, between `0.00507`
and `0.00508`. -/
theorem margin_radius :
    margin radiusSq = ⟨-10369 / 160000, 1 / 32⟩ ∧
      QSqrt.lt (rat (507 / 100000)) (margin radiusSq) = true ∧
      QSqrt.lt (margin radiusSq) (rat (508 / 100000)) = true := by
  decide +kernel

/-! ### The short walk -/

/-- The window centre `x = 93/100`, of the point `z = 2x - 1 = 0.86`. -/
def shortX : Rat := 93 / 100

/-- The six labels of the short walk: `0`, `e₀`, and `e₀ - eₖ` for `k = 1, 2, 3, 4`. -/
def shortLabels : List Label :=
  [#[0, 0, 0, 0, 0], #[1, 0, 0, 0, 0], #[1, -1, 0, 0, 0], #[1, 0, -1, 0, 0], #[1, 0, 0, -1, 0],
    #[1, 0, 0, 0, -1]]

/-- The component of `0` has six labels: `0`, its one neighbour `e₀`, and the four others at
distance two. -/
theorem short_component :
    layers radiusSq shortX = some [[#[0, 0, 0, 0, 0]], [#[1, 0, 0, 0, 0]],
      [#[1, -1, 0, 0, 0], #[1, 0, -1, 0, 0], #[1, 0, 0, -1, 0], #[1, 0, 0, 0, -1]]] ∧
      (component radiusSq shortX).map (·.size) = some 6 := by
  rw [layers, inWindow_radiusSq]
  decide +kernel

/-- `e₀` is joined to the five other labels, and each of these is a leaf. -/
theorem short_neighbours :
    shortLabels.map (fun n => (neighbours radiusSq shortX n).length) = [1, 5, 1, 1, 1, 1] := by
  rw [neighbours, inWindow_radiusSq]
  decide +kernel

/-- Two of the five edges cross a good level: those from `e₀ - e₂` and `e₀ - e₃` to `e₀`. -/
theorem short_goodCrossings :
    (edges radiusSq shortX shortLabels).length = 5 ∧
      goodCrossings radiusSq shortX shortLabels =
        [(#[1, 0, -1, 0, 0], 2), (#[1, 0, 0, -1, 0], 3)] := by
  rw [goodCrossings, edges, inWindow_radiusSq]
  decide +kernel

/-- The level `-1` of the coordinate `2` is good: the midpoint of the crossing edge is at
`-207/400 - 7√5/400 ≈ -0.5566`, and this clears the bound `L/2 - η` by
`72431/160000 - 161√5/800`, between `0.0026` and `0.0027`. The coordinate `3` has the same
values. -/
theorem short_goodMargin :
    nearestPlace shortX 2 (-1) = some ⟨-207 / 400, -7 / 400⟩ ∧
      goodMargin radiusSq shortX 2 (-1) = some ⟨72431 / 160000, -161 / 800⟩ ∧
      goodMargin radiusSq shortX 3 (-1) = goodMargin radiusSq shortX 2 (-1) ∧
      QSqrt.lt (rat (26 / 10000)) ⟨72431 / 160000, -161 / 800⟩ = true ∧
      QSqrt.lt ⟨72431 / 160000, -161 / 800⟩ (rat (27 / 10000)) = true := by
  decide +kernel

/-- Of the levels `-9, …, 9` of the coordinate `2`, only `-1` is good. -/
theorem short_levels :
    ((List.range 19).map fun i : Nat => (i : Int) - 9).filter
      (fun m => isGoodLevel radiusSq shortX 2 m == some true) = [-1] := by
  decide +kernel

/-- The good levels among `-13, …, 13` of the coordinate `2`, for the same window centre and growing
radii: four at `r = 1.8`, and from `r = 2` on only the level `-1`, up to `r = 2.14`. At `r = 2.141`
none is left. -/
theorem short_levels_of_radius :
    [9 / 5, 19 / 10, 39 / 20, 2, 213 / 100, 107 / 50, 2141 / 1000].map (fun r : Rat =>
      ((List.range 27).map fun i : Nat => (i : Int) - 13).filter
        (fun m => isGoodLevel (rat (r * r)) shortX 2 m == some true)) =
      [[-9, -1, 7, 12], [-1, 7, 12], [-1, 12], [-1], [-1], [-1], []] := by
  decide +kernel

/-- The label `e₀ - e₂` lies inside the window, with `(r/2)² - |P(n) - x|²` between `0.0160` and
`0.0161`, and its four other candidates lie outside, each with this margin below `-1/10`. -/
theorem short_windowMargin :
    windowMargin radiusSq shortX #[1, 0, -1, 0, 0] = ⟨3773 / 40000, -7 / 200⟩ ∧
      QSqrt.lt (rat (160 / 10000)) ⟨3773 / 40000, -7 / 200⟩ = true ∧
      QSqrt.lt ⟨3773 / 40000, -7 / 200⟩ (rat (161 / 10000)) = true ∧
      [0, 1, 3, 4].all (fun j =>
        QSqrt.lt (windowMargin radiusSq shortX (shift #[1, 0, -1, 0, 0] j 1)) (rat (-1 / 10))) =
          true := by
  decide +kernel

/-- The word of the short walk, `b b a a a a a b b b`, its letters applied from left to right. -/
def shortWord : List Letter := [.b, .b, .a, .a, .a, .a, .a, .b, .b, .b]

/-- The word visits the left centers `0`, `e₀ - e₁`, `e₀ - e₂`, waits there for five letters, and
goes on to `e₀ - e₃`, `e₀ - e₄` and `0`. Every letter acts, and the last frame is the first one,
so the point `z = 0.86` is back in its place. -/
theorem short_frames :
    (frames radiusSq shortX shortWord).map (·.1) =
        [#[0, 0, 0, 0, 0], #[1, -1, 0, 0, 0], #[1, 0, -1, 0, 0], #[1, 0, -1, 0, 0],
          #[1, 0, -1, 0, 0], #[1, 0, -1, 0, 0], #[1, 0, -1, 0, 0], #[1, 0, -1, 0, 0],
          #[1, 0, 0, -1, 0], #[1, 0, 0, 0, -1], #[0, 0, 0, 0, 0]] ∧
      (frames radiusSq shortX shortWord).map (·.2) = [0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0] ∧
      (shortWord.zip (frames radiusSq shortX shortWord)).all
        (fun (l, f) => inWindow radiusSq shortX (pivot l f)) = true := by
  decide +kernel

/-- Each letter of the word does to the point what it does to the frame, starting from
`z = 43/50`. -/
theorem short_stepAgrees :
    (pointOf shortX (zeroLabel, 0)).same ⟨Zeta5.ofInt 43, 50⟩ = true ∧
      (shortWord.zip (frames radiusSq shortX shortWord)).all
        (fun (l, f) => stepAgrees radiusSq shortX l f) = true := by
  decide +kernel

/-- While the walk waits at `e₀ - e₂`, the second to the fifth `a` find the point outside the right
disk: four of the five right centers met there are outside the window. -/
theorem short_wait :
    ((frames radiusSq shortX shortWord).map fun f =>
      inWindow radiusSq shortX (shift f.1 f.2 1)) =
      [true, true, true, false, false, false, false, true, true, true, true] := by
  decide +kernel

/-- The word `b b a b a a a a b b b`: the word of the short walk with a letter `b` tried while the
walk waits at `e₀ - e₂`. -/
def shortWordIdle : List Letter := [.b, .b, .a, .b, .a, .a, .a, .a, .b, .b, .b]

/-- The fourth letter of `shortWordIdle` is the only one that does not act; each letter does to the
point what it does to the frame, and the word returns to its first frame. -/
theorem short_idle :
    (shortWordIdle.zip (frames radiusSq shortX shortWordIdle)).map
        (fun (l, f) => inWindow radiusSq shortX (pivot l f)) =
        [true, true, true, false, true, true, true, true, true, true, true] ∧
      (shortWordIdle.zip (frames radiusSq shortX shortWordIdle)).all
        (fun (l, f) => stepAgrees radiusSq shortX l f) = true ∧
      (frames radiusSq shortX shortWordIdle).getLast? = some (zeroLabel, 0) := by
  decide +kernel

/-- The six labels describe 25 points: five for each label, and each of the five edges counts one
of them twice. -/
theorem short_orbit : (orbitNumerators shortX shortLabels).length = 25 := by
  decide +kernel

/-! ### The long walk -/

/-- The window centre `x = 1/5`, of the point `z = 2x - 1 = -0.6`. -/
def longX : Rat := 1 / 5

/-- The 131 labels of the component of `0`, by their distance from `0`. -/
def longLayers : List (List Label) := (layers radiusSq longX).getD []

/-- The labels of the long walk. -/
def longLabels : List Label := longLayers.flatten

/-- The search ends, and these are the labels it finds. The statements below about `longLayers` and
`longLabels` are evaluated on this list. -/
theorem long_layers_eq : layers radiusSq longX = some
    [[#[0, 0, 0, 0, 0]],
      [#[1, 0, 0, 0, 0], #[0, 1, 0, 0, 0], #[0, 0, 0, 0, 1]],
      [#[0, 1, -1, 0, 0], #[0, 0, 0, -1, 1]],
      [#[0, 1, -1, 1, 0], #[0, 0, 1, -1, 1]],
      [#[-1, 1, -1, 1, 0], #[0, 1, -1, 1, -1], #[-1, 0, 1, -1, 1], #[0, -1, 1, -1, 1]],
      [#[-1, 2, -1, 1, 0], #[0, 1, -1, 2, -1], #[-1, 0, 1, -1, 2], #[0, -1, 2, -1, 1]],
      [#[-1, 2, -2, 1, 0], #[0, 1, -2, 2, -1], #[-1, 0, 1, -2, 2], #[0, -1, 2, -2, 1]],
      [#[-1, 2, -2, 2, 0], #[-1, 2, -2, 1, 1], #[1, 1, -2, 2, -1], #[0, 2, -2, 2, -1],
        #[-1, 1, 1, -2, 2], #[-1, 0, 2, -2, 2], #[1, -1, 2, -2, 1], #[0, -1, 2, -2, 2]],
      [#[-1, 2, -3, 2, 0], #[-1, 2, -2, 2, -1], #[-2, 2, -2, 1, 1], #[1, 1, -2, 2, -2],
        #[0, 2, -3, 2, -1], #[-2, 1, 1, -2, 2], #[-1, -1, 2, -2, 2], #[-1, 0, 2, -3, 2],
        #[1, -2, 2, -2, 1], #[0, -1, 2, -3, 2]],
      [#[-1, 3, -3, 2, 0], #[-2, 3, -2, 1, 1], #[1, 1, -2, 3, -2], #[0, 2, -3, 3, -1],
        #[-2, 1, 1, -2, 3], #[-1, 0, 2, -3, 3], #[1, -2, 3, -2, 1], #[0, -1, 3, -3, 2]],
      [#[-2, 3, -3, 2, 0], #[-1, 3, -3, 2, -1], #[-2, 3, -3, 1, 1], #[-2, 3, -2, 0, 1],
        #[1, 1, -3, 3, -2], #[0, 2, -3, 3, -2], #[-2, 1, 0, -2, 3], #[-2, 1, 1, -3, 3],
        #[-2, 0, 2, -3, 3], #[-1, -1, 2, -3, 3], #[1, -2, 3, -3, 1], #[0, -2, 3, -3, 2]],
      [#[-2, 4, -3, 2, 0], #[-2, 3, -3, 2, 1], #[-1, 3, -3, 3, -1], #[-2, 3, -2, 0, 2],
        #[1, 2, -3, 3, -2], #[0, 2, -3, 4, -2], #[-2, 2, 0, -2, 3], #[-2, 1, 2, -3, 3],
        #[-2, 0, 2, -3, 4], #[-1, -1, 3, -3, 3], #[1, -2, 3, -3, 2], #[0, -2, 4, -3, 2]],
      [#[-2, 4, -4, 2, 0], #[-1, 3, -4, 3, -1], #[-3, 3, -2, 0, 2], #[0, 2, -4, 4, -2],
        #[-3, 2, 0, -2, 3], #[-2, 0, 2, -4, 4], #[-1, -1, 3, -4, 3], #[0, -2, 4, -4, 2]],
      [#[-2, 4, -4, 3, 0], #[-1, 4, -4, 3, -1], #[-3, 4, -2, 0, 2], #[-3, 3, -1, 0, 2],
        #[0, 3, -4, 4, -2], #[-3, 2, 0, -1, 3], #[-3, 2, 0, -2, 4], #[-2, 0, 3, -4, 4],
        #[-1, -1, 3, -4, 4], #[0, -2, 4, -4, 3]],
      [#[-2, 4, -4, 3, -1], #[-4, 4, -2, 0, 2], #[-3, 3, -1, -1, 2], #[-1, 3, -4, 4, -2],
        #[0, 3, -5, 4, -2], #[0, 3, -4, 4, -3], #[-3, 2, -1, -1, 3], #[-4, 2, 0, -2, 4],
        #[-2, -1, 3, -4, 4], #[-1, -2, 4, -4, 3], #[0, -3, 4, -4, 3], #[0, -2, 4, -5, 3]],
      [#[-4, 4, -2, 0, 3], #[-3, 3, -1, -1, 3], #[-4, 3, 0, -2, 4]],
      [#[-4, 4, -3, 0, 3], #[-4, 4, -2, -1, 3], #[-4, 3, -1, -1, 3], #[-4, 3, -1, -2, 4],
        #[-4, 3, 0, -3, 4]],
      [#[-4, 5, -3, 0, 3], #[-4, 4, -1, -1, 3], #[-4, 4, -2, -1, 4], #[-4, 3, -1, -1, 4],
        #[-4, 4, -1, -2, 4], #[-4, 3, 0, -3, 5]],
      [#[-5, 5, -3, 0, 3], #[-5, 4, -2, -1, 4], #[-5, 4, -1, -2, 4], #[-5, 3, 0, -3, 5]],
      [#[-5, 5, -3, 0, 4], #[-5, 5, -2, -1, 4], #[-5, 4, -1, -2, 5], #[-5, 4, 0, -3, 5]],
      [#[-5, 5, -3, -1, 4], #[-6, 5, -2, -1, 4], #[-6, 4, -1, -2, 5], #[-5, 4, -1, -3, 5]],
      [#[-6, 5, -2, -1, 5], #[-6, 5, -1, -2, 5]],
      [#[-6, 5, -2, -2, 5]],
      [#[-6, 6, -2, -2, 5], #[-6, 5, -2, -2, 6]]] := by
  rw [layers, inWindow_radiusSq]
  decide +kernel

/-- A shortest path from `0` to the leaf `(0, 3, -5, 4, -2)`. -/
def longPath : List Label := [#[0, 0, 0, 0, 0], #[0, 1, 0, 0, 0], #[0, 1, -1, 0, 0],
  #[0, 1, -1, 1, 0], #[0, 1, -1, 1, -1], #[0, 1, -1, 2, -1], #[0, 1, -2, 2, -1],
  #[0, 2, -2, 2, -1], #[0, 2, -3, 2, -1], #[0, 2, -3, 3, -1], #[0, 2, -3, 3, -2],
  #[0, 2, -3, 4, -2], #[0, 2, -4, 4, -2], #[0, 3, -4, 4, -2], #[0, 3, -5, 4, -2]]

/-- The leaf `(0, 3, -5, 4, -2)` of the long walk. -/
def longLeaf : Label := #[0, 3, -5, 4, -2]

/-- The search ends: the numbers of labels at the distances `0, 1, …, 23` from `0`, and no label at
distance `24`. -/
theorem long_layers :
    (layers radiusSq longX).map (·.map List.length) =
      some [1, 3, 2, 2, 4, 4, 4, 8, 10, 8, 12, 12, 8, 10, 12, 3, 5, 6, 4, 4, 4, 2, 1, 2] := by
  rw [long_layers_eq]
  decide +kernel

/-- The component of `0` has 131 labels, 67 left centers and 64 right centers, and 144 edges. -/
theorem long_component :
    longLabels.length = 131 ∧ (longLabels.filter (weight · == 0)).length = 67 ∧
      (longLabels.filter (weight · == 1)).length = 64 ∧
      (edges radiusSq longX longLabels).length = 144 := by
  rw [edges, inWindow_radiusSq, longLabels, longLayers, long_layers_eq]
  decide +kernel

/-- The least and the greatest value of each coordinate on the component. -/
theorem long_extent :
    (List.range 5).map (fun j => longLabels.foldl
      (fun (lo, hi) n => (min lo (n.getD j 0), max hi (n.getD j 0))) ((0, 0) : Int × Int)) =
      [(-6, 1), (-3, 6), (-5, 4), (-5, 4), (-3, 6)] := by
  rw [longLabels, longLayers, long_layers_eq]
  decide +kernel

/-- Exactly two of the 144 edges cross a good level: the level `-5` of the coordinates `2`
and `3`. -/
theorem long_goodCrossings :
    goodCrossings radiusSq longX longLabels =
      [(#[0, 3, -5, 4, -2], 2), (#[0, -2, 4, -5, 3], 3)] := by
  rw [goodCrossings, edges, inWindow_radiusSq, longLabels, longLayers, long_layers_eq]
  decide +kernel

/-- `longPath` is a path of the center graph from `0` to the leaf, and the leaf is 14 steps
from `0`. -/
theorem long_path :
    longPath.head? = some zeroLabel ∧ longPath.getLast? = some longLeaf ∧
      (longPath.zip longPath.tail).all
        (fun (n, m) => (neighbours radiusSq longX n).contains m) = true ∧
      longLayers.findIdx? (·.contains longLeaf) = some 14 := by
  rw [neighbours, inWindow_radiusSq, longLayers, long_layers_eq]
  decide +kernel

/-- The only neighbour of the leaf is `(0, 3, -4, 4, -2)`, which has four. -/
theorem long_leaf :
    neighbours radiusSq longX longLeaf = [#[0, 3, -4, 4, -2]] ∧
      (neighbours radiusSq longX #[0, 3, -4, 4, -2]).length = 4 := by
  rw [neighbours, inWindow_radiusSq]
  decide +kernel

/-- The level `-5` of the coordinate `2` is good: the midpoint of the crossing edge is at
`-57/10 + 23√5/10 ≈ -0.5570`, and this clears the bound `L/2 - η` by
`901631/160000 - 403√5/160`, between `0.0030` and `0.0031`. -/
theorem long_goodMargin :
    nearestPlace longX 2 (-5) = some ⟨-57 / 10, 23 / 10⟩ ∧
      goodMargin radiusSq longX 2 (-5) = some ⟨901631 / 160000, -403 / 160⟩ ∧
      QSqrt.lt (rat (30 / 10000)) ⟨901631 / 160000, -403 / 160⟩ = true ∧
      QSqrt.lt ⟨901631 / 160000, -403 / 160⟩ (rat (31 / 10000)) = true := by
  decide +kernel

/-- Along the path the least margin `(r/2)² - |P(n) - x|²` against the window is that of the leaf,
between `0.0054` and `0.0055`; the four other candidates of the leaf lie outside the window, each
with this margin below `-1/10`. -/
theorem long_windowMargin :
    longPath.all (fun n =>
        QSqrt.le (windowMargin radiusSq longX longLeaf) (windowMargin radiusSq longX n)) = true ∧
      QSqrt.lt (rat (54 / 10000)) (windowMargin radiusSq longX longLeaf) = true ∧
      QSqrt.lt (windowMargin radiusSq longX longLeaf) (rat (55 / 10000)) = true ∧
      [0, 1, 3, 4].all (fun j =>
        QSqrt.lt (windowMargin radiusSq longX (shift longLeaf j 1)) (rat (-1 / 10))) = true := by
  decide +kernel

/-- For each coordinate, the good levels nearest to the gap `|m| ≤ 2`, below and above it. They are
the walls that the proof of confinement can use for this window; the labels of the component stay
far from most of them (`long_extent`). -/
theorem long_walls :
    (List.range 5).map (fun j => wallsBeyond radiusSq longX j (-3) 3 150) =
      [(some (-87), some 57), (some (-16), some 128), (some (-5), some 139),
        (some (-5), some 139), (some (-16), some 128)] := by
  decide +kernel

/-! ### Labels with large coordinates and small projections -/

/-- The labels `n₀, n₁, …` with `n₀ = (0, 1, -1, -1, 1)`, `n₁ = (2, -1, 0, 0, -1)` and
`nₖ₊₂ = nₖ - nₖ₊₁`, for `k < 6`. -/
def nearLabels : List Label :=
  [#[0, 1, -1, -1, 1], #[2, -1, 0, 0, -1], #[-2, 2, -1, -1, 2], #[4, -3, 1, 1, -3],
    #[-6, 5, -2, -2, 5], #[10, -8, 3, 3, -8]]

/-- The labels `nearLabels` have weight zero and their projections are the real numbers
`√5 φ⁻ᵏ`, each `φ⁻¹` times the one before: the places shrink toward `0` while the coordinates
grow. -/
theorem near_labels :
    nearLabels.all (fun n => weight n == 0 && (proj n).conj == proj n) = true ∧
      (nearLabels.map fun n => (proj n).realPart) =
        [⟨0, 1⟩, ⟨5 / 2, -1 / 2⟩, ⟨-5 / 2, 3 / 2⟩, ⟨5, -2⟩, ⟨-15 / 2, 7 / 2⟩, ⟨25 / 2, -11 / 2⟩] ∧
      (nearLabels.zip nearLabels.tail).all
        (fun (n, m) => proj m == phiInv * proj n) = true := by
  decide +kernel

/-! ### The component at `r = 2.14`, `x = 7/100` -/

/-- `r² = 2.14²`. -/
def narrowRadiusSq : QSqrt5 := rat (107 / 50 * (107 / 50))

/-- The window centre `x = 7/100`. -/
def narrowX : Rat := 7 / 100

/-- The component of `0` is `0` and its five neighbours `eₖ`, which are leaves. -/
theorem narrow_component :
    layers narrowRadiusSq narrowX = some [[#[0, 0, 0, 0, 0]],
      [#[1, 0, 0, 0, 0], #[0, 1, 0, 0, 0], #[0, 0, 1, 0, 0], #[0, 0, 0, 1, 0],
        #[0, 0, 0, 0, 1]]] := by
  decide +kernel

/-- The edges from `0` to `e₂` and to `e₃` cross the good level `0`, at the first step of a walk
from `0`. -/
theorem narrow_goodCrossings :
    goodCrossings narrowRadiusSq narrowX [#[0, 0, 0, 0, 0], #[1, 0, 0, 0, 0], #[0, 1, 0, 0, 0],
      #[0, 0, 1, 0, 0], #[0, 0, 0, 1, 0], #[0, 0, 0, 0, 1]] =
      [(#[0, 0, 0, 0, 0], 2), (#[0, 0, 0, 0, 0], 3)] := by
  decide +kernel

/-- The level `0` clears the bound `L/2 - η` by `18001/40000 - 161√5/800`, which is positive and
less than `1/50000`. -/
theorem narrow_goodMargin :
    goodMargin narrowRadiusSq narrowX 2 0 = some ⟨18001 / 40000, -161 / 800⟩ ∧
      QSqrt.lt (rat 0) ⟨18001 / 40000, -161 / 800⟩ = true ∧
      QSqrt.lt ⟨18001 / 40000, -161 / 800⟩ (rat (1 / 50000)) = true := by
  decide +kernel

end TDCSGFigures.Examples

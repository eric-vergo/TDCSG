/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the film of the front page

The orbit of `0` at the radii `1.5`, `1.95`, `2.05` and `2.1`, with 9, 71, 151 and 801 places, and
the first places of the infinite orbit at the critical radius `√(3 + φ)`
(`TDCSG.CriticalRadius.infinite_orbit_zero_five`).

The point `0` has the window centre `x = 1/2`. Its places are read off from the labels of the
component of `0` in the center graph, five for each label (`places`), in the order of the distance
from `0` in that graph. The orbit engine finds the same places (`TDCSGTests.FilmData`).
-/

namespace TDCSGFigures.Films.Front

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-- The window centre `1/2` of the point `0`. -/
def centre : Rat := 1 / 2

/-- The radii of the film below the critical one, with the number of places of `0`. -/
def keys : List (Rat × Nat) := [(3 / 2, 9), (39 / 20, 71), (41 / 20, 151), (21 / 10, 801)]

/-- The labels of the component of `0` at the radius `r`, by their distance from `0`. -/
def labels (r : Rat) : List Label :=
  ((integerLayers (r.num * r.num) (r.den * r.den : Nat) 1 2 64).getD []).flatten

/-- The five places of `0` that the label `n` describes: `c + (1 - 2 P(n)) ζʲ`, with the center
`c = -1` for weight zero and `c = 1` for weight one. -/
def placesOf (n : Label) : List Zeta5 :=
  let s : Int := if weight n == 0 then 1 else -1
  (List.range 5).map fun j =>
    let g := fun i => (if i == j then 1 else 0) - 2 * n.getD ((i + 5 - j) % 5) 0
    let g4 := g 4
    ⟨#[g 0 - s - g4, g 1 - g4, g 2 - g4, g 3 - g4]⟩

/-- The places of `0` at the radius `r`, each once. -/
def places (r : Rat) : List Zeta5 := newPoints .empty ((labels r).flatMap placesOf)

/-- The places at the radius `r'` that are no places at `r`: the marks that fade in. -/
def newPlaces (r r' : Rat) : List Zeta5 :=
  newPoints (keySet ((labels r).flatMap placesOf)) ((labels r').flatMap placesOf)

/-- `placesOf` agrees with the formula in `ℤ[ζ₅]`, for the 18 labels at `r = 1.95`. -/
theorem placesOf_eq : (labels (39 / 20)).all (fun n =>
    placesOf n == (List.range 5).map fun j =>
      Zeta5.ofInt (if weight n == 0 then -1 else 1) +
        (Zeta5.ofInt 1 - Zeta5.ofInt 2 * proj n) * zeta j) = true := by
  decide +kernel

/-- At the four radii the search of the center graph ends. It finds 2, 18, 38 and 206 labels, joined
by 1, 19, 39 and 229 edges. -/
theorem components :
    keys.map (fun (r, _) => (integerLayers (r.num * r.num) (r.den * r.den : Nat) 1 2 64).map
      fun ls => (ls.flatten.length,
        (edgesIn (windowTest (r.num * r.num) (r.den * r.den : Nat) 1 2) ls.flatten).length)) =
      [some (2, 1), some (18, 19), some (38, 39), some (206, 229)] := by
  decide +kernel

/-- The labels are those of the center graph. -/
theorem labels_eq (r : Rat) (hr : r ∈ keys.map (·.1)) :
    labels r = ((layers (rat (r * r)) centre).getD []).flatten := by
  simp only [keys, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [show rat (3 / 2 * (3 / 2)) = rat (((9 : Int) : Rat) / ((4 : Int) : Rat)) by decide +kernel,
      layers_rat 9 (by decide)]
    decide +kernel
  · rw [show rat (39 / 20 * (39 / 20)) = rat (((1521 : Int) : Rat) / ((400 : Int) : Rat)) by
      decide +kernel, layers_rat 1521 (by decide)]
    decide +kernel
  · rw [show rat (41 / 20 * (41 / 20)) = rat (((1681 : Int) : Rat) / ((400 : Int) : Rat)) by
      decide +kernel, layers_rat 1681 (by decide)]
    decide +kernel
  · rw [show rat (21 / 10 * (21 / 10)) = rat (((441 : Int) : Rat) / ((100 : Int) : Rat)) by
      decide +kernel, layers_rat 441 (by decide)]
    decide +kernel

/-- **The counter of the film**: `0` has 9, 71, 151 and 801 places at the four radii. -/
theorem place_counts :
    keys.map (fun (r, _) => pointCount ((labels r).flatMap placesOf)) =
      keys.map (fun (_, k) => some k) := by
  decide +kernel

/-- Each radius keeps the places of the one before it: 62, 80 and 650 places are new. -/
theorem places_nested :
    ((keys.zip keys.tail).map fun ((r, _), (r', _)) => (newPlaces r r').length) =
      [62, 80, 650] := by
  decide +kernel

/-- The word `a a a a a b b b b b`: the turns of step 2 at `r = 3/2`. -/
def openingWord : List Letter := [.a, .a, .a, .a, .a, .b, .b, .b, .b, .b]

/-- At `r = 3/2` the point `0` lies in both disks, but its four other places on the left circle
about `-1` lie outside the right disk, and its four other places about `1` outside the left disk. So
the film turns the left disk five times, back to `0`, and then the right one: the word visits all
nine places and every letter acts. A letter `b` after a single `a` would not move the point. -/
theorem opening :
    let path := trace (rat (9 / 4)) openingWord origin
    pointCount path = some 9 ∧ path[5]? == some origin ∧ path[10]? == some origin ∧
      (openingWord.zip path).all (fun (l, z) => l.covers (rat (9 / 4)) z) = true ∧
      Letter.b.covers (rat (9 / 4)) aZero = false := by
  decide +kernel

/-- The point `2 P(n) - 1`, twice the center of the label `n` measured from the window centre
`1/2`. -/
def doubled (n : Label) : Zeta5 :=
  match n with
  | ⟨[a, b, c, d, e]⟩ => ⟨#[2 * (a - e) - 1, 2 * (b - e), 2 * (c - e), 2 * (d - e)]⟩
  | n => Zeta5.ofInt 2 * proj n - Zeta5.ofInt 1

/-- The window test at the critical radius for the window centre `1/2`: `|2 P(n) - 1|² ≤ 3 + φ`. -/
def criticalWindow (n : Label) : Bool := normLe 1 7 1 (doubled n)

/-- The first `k` layers of the component of `0` at the critical radius: the labels at the distances
`0, …, k - 1` from `0`. -/
def criticalLayers (k : Nat) : List (List Label) :=
  ((List.range k).foldl (fun (ls, prev, cur) _ =>
    (cur :: ls, cur, fresh prev (cur.flatMap (neighboursIn criticalWindow))))
    (([] : List (List Label)), ([] : List Label), [zeroLabel])).1.reverse

/-- The first places of the infinite orbit at the critical radius: those of the labels at distance
less than `k` from `0`. The counter shows no number here: the orbit is infinite. -/
def criticalPlaces (k : Nat) : List Zeta5 :=
  newPoints .empty ((criticalLayers k).flatten.flatMap placesOf)

/-- At the critical radius every one of the first 16 layers has labels, 138 together, and they give
543 places. -/
theorem criticalLayers_length :
    (criticalLayers 16).map List.length =
      [1, 3, 4, 4, 6, 6, 4, 6, 8, 8, 12, 15, 12, 13, 18, 18] ∧
      pointCount ((criticalLayers 16).flatten.flatMap placesOf) = some 543 := by
  decide +kernel

/-- On the labels of the first eight layers and their neighbours `criticalWindow` is the window
test. -/
theorem criticalWindow_eq :
    (criticalLayers 8).flatten.all (fun n =>
      criticalWindow n == inWindow threePlusPhi centre n && (List.range 5).all fun j =>
        let m := step n j
        criticalWindow m == inWindow threePlusPhi centre m) = true := by
  decide +kernel

end TDCSGFigures.Films.Front

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.RunningExamples

/-!
# Common tools of the films' data

Small exact tools that the data files of the films share: a test that the entries of a list are
distinct, rational bounds of a number of `ℚ(√d)`, keys that make points of `ℤ[ζ₅]` cheap to compare,
walks in the center graph given by the directions of their steps, and the search of the center graph
with the window test in integers (`layers_rat`).

The files `TDCSGFigures.Data.Films.*` hold what the films of the blueprint draw, one file for each
chapter: the numbers and points, and theorems, evaluated by the kernel (`decide +kernel`), with the
facts that the captions state. They hold no drawing. A definition whose docstring says
*illustration* fixes a layout or a decimal value taken from elsewhere, and is not exact data.
-/

namespace TDCSGFigures.Films

open PILean.Exact TDCSGFigures TDCSGFigures.Examples

/-- Whether no entry of the list occurs twice. -/
def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: l => !l.contains a && allDistinct l

/-- Whether `lo < t < hi`, for rational bounds. -/
def isBetween {d : Nat} [QSqrt.NonSquare d] (lo hi : Rat) (t : QSqrt d) : Bool :=
  QSqrt.lt (QSqrt.ofRat lo) t && QSqrt.lt t (QSqrt.ofRat hi)

/-- The integers `lo, lo + 1, …, lo + n - 1`. -/
def intsFrom (lo : Int) (n : Nat) : List Int := (List.range n).map fun i : Nat => lo + i

/-! ### Keys of points -/

/-- A natural number that determines a point of `ℤ[ζ₅]` whose coefficients are smaller than `4096`
in absolute value: its coefficients as digits. -/
def pointKey (z : Zeta5) : Nat := z.c.foldl (fun k c => 8192 * k + (c + 4096).toNat) 0

/-- Whether the point has four coefficients, all smaller than `4096` in absolute value. -/
def keyFits (z : Zeta5) : Bool := z.c.size == 4 && z.c.all fun c => -4096 < c && c < 4096

/-- A set of natural numbers as a binary search tree, for lists with many entries. -/
inductive KeySet where
  /-- The empty set. -/
  | empty
  /-- The smaller members, a member, and the larger ones. -/
  | node (smaller : KeySet) (k : Nat) (larger : KeySet)

/-- Whether `k` is in the set. -/
def KeySet.contains (k : Nat) : KeySet → Bool
  | .empty => false
  | .node s m l => if k == m then true else if Nat.ble k m then s.contains k else l.contains k

/-- The set with `k` added. -/
def KeySet.insert (k : Nat) : KeySet → KeySet
  | .empty => .node .empty k .empty
  | .node s m l => if k == m then .node s m l
    else if Nat.ble k m then .node (s.insert k) m l else .node s m (l.insert k)

/-- The set of the keys of the points. -/
def keySet (zs : List Zeta5) : KeySet := zs.foldl (fun s z => s.insert (pointKey z)) .empty

/-- The points of the list that are not in `seen`, each once, in order of appearance. -/
def newPoints (seen : KeySet) : List Zeta5 → List Zeta5
  | [] => []
  | z :: zs =>
    if seen.contains (pointKey z) then newPoints seen zs
    else z :: newPoints (seen.insert (pointKey z)) zs

/-- How many different points the list has, if the keys of all of them fit. -/
def pointCount (zs : List Zeta5) : Option Nat :=
  if zs.all keyFits then some (newPoints .empty zs).length else none

/-! ### Absolute values in integers -/

/-- Whether `2 k |z|² ≤ u + v √5`, computed in integers if `z` is given by four coefficients. -/
def normLe (k u v : Int) (z : Zeta5) : Bool :=
  match z with
  | ⟨⟨[c0, c1, c2, c3]⟩⟩ =>
    let t1 := c0 * c1 + c1 * c2 + c2 * c3
    let t2 := c0 * c2 + c1 * c3 + c0 * c3
    nonnegInt (u - k * (2 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3) - t1 - t2)) (v - k * (t1 - t2))
  | z => QSqrt.le z.normSq ⟨(u : Rat) / (2 * k), (v : Rat) / (2 * k)⟩

/-- `normLe` decides `|z|² ≤ (u + v √5) / (2k)` for `k > 0`. -/
theorem normLe_eq {k : Int} (hk : 0 < k) (u v : Int) (z : Zeta5) :
    normLe k u v z = QSqrt.le z.normSq ⟨(u : Rat) / (2 * k), (v : Rat) / (2 * k)⟩ := by
  unfold normLe
  split
  · next c0 c1 c2 c3 =>
    have hk' : (k : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_lt_intCast.2 hk)
    refine (?_ : _ = QSqrt.nonneg (QSqrt.sub _ (Zeta5.normSq _)))
    rw [normSq_four]
    refine (nonneg_eq_nonnegInt (k := 2 * k) (by omega) ?_ ?_).symm
    · change ((u : Rat) / (2 * k) - _) * _ = _
      simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add]
      grind
    · change ((v : Rat) / (2 * k) - _) * _ = _
      simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add]
      grind
  · rfl

/-! ### Walks in the center graph -/

/-- The label after a step in the direction `j`: forward from weight zero, backward from weight
one. -/
def step (n : Label) (j : Nat) : Label := shift n j (if weight n == 0 then 1 else -1)

/-- The labels of the walk from `n` with steps in the directions `js`. -/
def walkFrom (n : Label) (js : List Nat) : List Label := js.scanl step n

/-- The change of counters from `n` to `m`, if exactly one counter changes: its index and by how
much. -/
def counterMove (n m : Label) : Option (Nat × Int) :=
  match (List.range 5).filter fun j => n.getD j 0 != m.getD j 0 with
  | [j] => some (j, m.getD j 0 - n.getD j 0)
  | _ => none

/-- The changes of counters along a walk. -/
def counterMoves (w : List Label) : List (Option (Nat × Int)) :=
  (w.zip w.tail).map fun (n, m) => counterMove n m

/-- The search of the center graph for a rational squared radius, with the window test in
integers. -/
def integerLayers (rn rd p q : Int) (fuel : Nat) : Option (List (List Label)) :=
  layersFrom (windowTest rn rd p q) fuel [] [zeroLabel]

/-- `integerLayers` finds the layers of the center graph. -/
theorem layers_rat (rn : Int) {rd : Int} (hrd : 0 < rd) (x : Rat) (fuel : Nat) :
    layers (rat ((rn : Rat) / rd)) x fuel = integerLayers rn rd x.num x.den fuel := by
  rw [layers, integerLayers]
  congr 1
  funext n
  exact inWindow_rat rn hrd x n

/-- The good levels among `ms`, for the coordinate `j`. -/
def wallsAmong (r2 : QSqrt5) (x : Rat) (j : Nat) (ms : List Int) : List Int :=
  ms.filter fun m => isGoodLevel r2 x j m == some true

end TDCSGFigures.Films

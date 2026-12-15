/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.CrossCellRecovery
import TDCSG.Physics.RouteOverlapData

open scoped Matrix ComplexConjugate
open TDCSG.Physics HiddenLocation CrossCell
open TDCSG.Physics.LossCirculation.Data
open TDCSG.Physics.RouteOverlap.Data
open TDCSG.Five.GoldenTransfer

#print axioms CrossCell.Exact
#print axioms exact_on_cell_iff
#print axioms row_eq_zero_of_small_fibre
#print axioms restrict_of_small_fibres
#print axioms CrossCell.card_le_of_involution
#print axioms card_le_of_large_cell
#print axioms exact_nine_reversal
#print axioms exact_of_disjoint_cell
#print axioms exact_of_supplied_route
#print axioms packed_of_reflection
#print axioms packed_single_eq_branches
#print axioms coherent_copy_iff

section

variable {X E Y I P D : Type*} [Fintype X] [Fintype E] [Fintype Y] [Fintype I]
  [Fintype P] [Fintype D] [DecidableEq I] [DecidableEq E] [DecidableEq Y]

example (lost : Bool → X → E) (kept : Bool → X → Y)
    (ι : Fin 9 → X) (hι : Function.Injective ι) (e : Bool → E)
    (he : ∀ r i, lost r (ι i) = e r) (hk : ∀ r, Function.Injective (kept r))
    (small : ∀ x ∉ Set.range ι, ∃ r, Fintype.card {y // lost r y = lost r x} ≤ 5)
    (halign : ∀ i, kept false (ι i) = kept true (ι i.rev))
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : CrossCell.Exact lost kept a encode decode) :
    Fintype.card I ≤ 5 := by
  simpa using CrossCell.card_le_of_involution lost kept ι hι e he
    (fun r _ _ h ↦ hk r (congrArg Prod.snd h)) (fun r ↦ (hk r).comp hι)
    (by simpa using small) Fin.rev Fin.rev_rev halign orbit representative orbit_representative
    a ha encode present decode complete h

end

/-- The two aligned cells have disjoint erased labels on both routes. -/
private def cell : Bool × Bool → Bool := Prod.fst

private def reflected (r : Bool) (x : Bool × Bool) : Bool × Bool :=
  (!r == !x.1, x.2)

private theorem reflected_inj (r : Bool) : Function.Injective (reflected r) := by
  cases r <;> decide

private theorem reflection (x : Bool × Bool) :
    reflected false x = reflected true (!x.1, x.2) :=
  (by decide : ∀ x : Bool × Bool, reflected false x = reflected true (!x.1, x.2)) x

private theorem no_copy (label : Bool → Bool × Bool → Bool)
    (hd : label false (false, false) ≠ label true (true, false)) :
    ¬ ∃ V : Matrix (Bool × (Bool × Bool)) (Bool × Bool) ℂ, Vᴴ * V = 1 ∧
      ∀ r, V * RouteOverlap.write (reflected r) =
        RouteOverlap.write (fun x ↦ (label r x, reflected r x)) := by
  rw [coherent_copy_iff]
  rintro ⟨get, hg⟩
  exact hd ((hg false (false, false)).symm.trans
    ((congrArg get (reflection (false, false))).trans (hg true (true, false))))

example : ¬ ∃ V : Matrix (Bool × (Bool × Bool)) (Bool × Bool) ℂ, Vᴴ * V = 1 ∧
    ∀ r, V * RouteOverlap.write (reflected r) =
      RouteOverlap.write (fun x ↦ (r, reflected r x)) :=
  no_copy (fun r _ ↦ r) (by decide)

example : ¬ ∃ V : Matrix (Bool × (Bool × Bool)) (Bool × Bool) ℂ, Vᴴ * V = 1 ∧
    ∀ r, V * RouteOverlap.write (reflected r) =
      RouteOverlap.write (fun x ↦ (cell x, reflected r x)) :=
  no_copy (fun _ ↦ cell) (by decide)

example (a : Bool → ℂ) :
    let x : Bool × Bool := (false, false)
    let y : Bool × Bool := (false, true)
    packed a (fun _ ↦ cell) reflected (Matrix.single x y 1)
      (reflected false x) (reflected false y) = a false * conj (a false) := by
  dsimp only
  rw [packed_of_reflection _ _ (fun x ↦ (!x.1, x.2)) reflection reflected_inj]
  simp [cell]

example (a : Bool → ℂ) :
    let x : Bool × Bool := (false, false)
    let y : Bool × Bool := (true, true)
    packed a (fun _ ↦ cell) reflected (Matrix.single x y 1)
      (reflected false x) (reflected false y) = 0 := by
  dsimp only
  rw [packed_of_reflection _ _ (fun x ↦ (!x.1, x.2)) reflection reflected_inj]
  simp [cell]

/-- Logical matrix units can be read even when the physical encoding
coherently occupies both cells and the cell label cannot be reattached. -/
example (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (i j : Bool) :
    let ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      (1 / 2 : ℂ) • Matrix.of (fun x y ↦ if x.2 = i ∧ y.2 = j then 1 else 0)
    (∑ c : Bool, packed a (fun _ ↦ cell) reflected ρ
      (reflected false (c, i)) (reflected false (c, j))) = 1 := by
  dsimp only
  simp only [packed_of_reflection _ _ (fun x ↦ (!x.1, x.2)) reflection reflected_inj,
    cell, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, eq_self, and_self, ite_true, mul_one,
    Fintype.sum_bool]
  rw [Fintype.sum_bool] at ha
  linear_combination ha

private def erased (r : Bool) (row : Row) : ByteArray :=
  if r then row.lostMinus else row.lostPlus

private def survivors (r : Bool) (row : Row) : ByteArray :=
  if r then row.keptMinus else row.keptPlus

private def distinct (xs : Array ByteArray) : Nat :=
  (xs.foldl (fun (seen : Std.HashSet ByteArray) x ↦ seen.insert x) {}).size

private def insist (test : Bool) (failure : String) : IO Unit :=
  unless test do throw (IO.userError failure)

def main : IO Unit := do
  let some photo := (walk #[67] 13)[0]? | throw (IO.userError "Missing transfer snapshot")
  let centres := rows photo 8
  let offsets := hardware photo centres 5
  let rs := physical .none (photograph photo offsets centres)
  let main := #[70, 73, 82, 86, 95, 104, 108, 117, 120]
  insist (offsets.size == 1391 && rs.size == 191 && distinct (rs.map Row.whole) == 191)
    "Unexpected hardware or repeated whole words"
  insist (rs.all fun row ↦ [false, true].all fun r ↦
    (erased r row).size == 22 && (survivors r row).size == 1369)
    "Unexpected erased or retained lengths"
  let some anchor := rs[70]? | throw (IO.userError "Missing anchor")
  let cellOf (row : Row) := (row.lostPlus, row.lostMinus)
  let measuredMain := rs.zipIdx.filterMap fun (row, i) =>
    if cellOf row == cellOf anchor then some i else none
  insist (measuredMain == main) "Unexpected nine-row cell"
  let order := (Array.range 1369).reverse
  insist (validOrder 1369 order) "Invalid coordinate permutation"
  let original := coincidences rs (Array.range 1369)
  let reversed := coincidences rs order
  insist (original.isEmpty && reversed == (Array.range 191).map (fun i ↦ (i, 190 - i)))
    "Unexpected original or reversed route match"
  let plus := rs.map Row.keptPlus
  let minus := rs.map Row.keptMinus
  let reverseMinus := minus.map (pack order)
  insist (distinct plus == 191 && distinct minus == 191 && distinct reverseMinus == 191)
    "A route is not injective on the full crop"
  insist (distinct (plus ++ minus) == 382 && distinct (plus ++ reverseMinus) == 191)
    "Unexpected packed image size"
  let mut cross := 0
  let mut fibres := #[]
  for (row, j) in rs.zipIdx do
    let some partner := rs[190 - j]? | throw (IO.userError "Missing reflected row")
    if cellOf row != cellOf partner then cross := cross + 1
    if !main.contains j then
      let fibre (r : Bool) := (rs.filter fun q ↦ erased r q == erased r row).size
      fibres := fibres.push (min (fibre false) (fibre true))
    else
      let some k := main.toList.idxOf? j | throw (IO.userError "Missing cell index")
      insist (main[8 - k]? == some (190 - j)) "Reflection leaves the chosen cell"
  insist (cross == 178 && fibres.foldl max 0 == 4) "Cross-cell count or small-fibre bound failed"
  let paired := #[(8, 182), (178, 12)]
  let some x := rs[8]? | throw (IO.userError "Missing paired row")
  let some y := rs[178]? | throw (IO.userError "Missing paired row")
  let some fx := rs[182]? | throw (IO.userError "Missing paired row")
  let some fy := rs[12]? | throw (IO.userError "Missing paired row")
  insist (paired.all reversed.contains && cellOf x == cellOf y && cellOf fx == cellOf fy &&
    x.lostPlus != fx.lostPlus && x.lostMinus != fx.lostMinus)
    "The two paired cells do not give the off-diagonal test"
  IO.println s!"{rs.size} whole words, {cross} cross-cell matches under reversal"
  IO.println s!"Original/reversed pooled output sizes 382/191"
  IO.println s!"Maximum of smaller outside fibres: {fibres.foldl max 0}"
  IO.println s!"Paired cells: {repr paired}"
  IO.println "Exact dimensions: reversed hidden 5, reversed supplied 9, original hidden 9"

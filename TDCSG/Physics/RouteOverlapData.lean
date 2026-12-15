/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.LossCirculationData

/-!
# Survivor repacking on the nine-row frozen cell

The route-dependent permutations act on survivor coordinates alone. The
cell is chosen from the deduplicated bare inputs before either permutation.
-/

@[expose] public section

namespace TDCSG.Physics.RouteOverlap.Data

open TDCSG.Five.GoldenTransfer
open LossCirculation.Data

/-- The two erasures and the photographs are exactly those of the first
frozen transfer crop. -/
def trainingCell : Except String (Array Row) := do
  let some photo := (walk #[67] 13)[0]? | throw "Missing transfer snapshot"
  let centres := rows photo 8
  let ports := hardware photo centres 5
  if ports.size != 1391 || (split ports false).1.size != 22 ||
      (split ports true).1.size != 22 then
    throw "Unexpected frozen hardware"
  let physicalRows := physical .none (photograph photo ports centres)
  let cell := (graph .none physicalRows).cells.largest
  if physicalRows.size != 191 || cell != #[70, 73, 82, 86, 95, 104, 108, 117, 120] then
    throw "Unexpected physical cell"
  return cell.filterMap (fun i ↦ physicalRows[i]?)

/-- Read the survivors in the specified order of original packed indices. -/
def pack (order : Array Nat) (word : ByteArray) : ByteArray :=
  ⟨order.map (fun i ↦ word.data[i]!)⟩

/-- Reorder equal-weight binary words by matching their zero and one
coordinates separately, in increasing index order within each class. -/
def align (source target : ByteArray) : Array Nat := Id.run do
  let (zeroes, ones) := (Array.range source.size).foldl (fun (zs, os) i ↦
    if source.data[i]! == 0 then (zs.push i, os) else (zs, os.push i)) (#[], #[])
  let mut nextZero := 0
  let mut nextOne := 0
  let mut order := Array.emptyWithCapacity target.size
  for bit in target.data do
    if bit == 0 then
      order := order.push (zeroes[nextZero]?.getD source.size)
      nextZero := nextZero + 1
    else
      order := order.push (ones[nextOne]?.getD source.size)
      nextOne := nextOne + 1
  return order

/-- Align columns by their full bit patterns across the selected rows.
Matching equal column patterns gives one common coordinate permutation. -/
def alignColumns (size : Nat) (source target : Array ByteArray) : Array Nat := Id.run do
  let pattern (words : Array ByteArray) (i : Nat) : ByteArray :=
    ⟨words.map (fun word ↦ word.data[i]!)⟩
  let mut columns : Std.HashMap ByteArray (List Nat) := {}
  for i in (Array.range size).reverse do
    let key := pattern source i
    columns := columns.insert key (i :: columns.getD key [])
  let mut order := Array.emptyWithCapacity size
  for i in [:size] do
    let key := pattern target i
    let j :: rest := columns.getD key [] | return #[]
    columns := columns.insert key rest
    order := order.push j
  return order

/-- The same permutation is used for every input on the negative route. -/
def validOrder (size : Nat) (order : Array Nat) : Bool :=
  order.size == size && order.all (· < size) &&
    (order.foldl (fun (seen : Std.HashSet Nat) i ↦ seen.insert i) {}).size == size

/-- Cross-route coincidences, indexed by the positive and negative source rows. -/
def coincidences (cell : Array Row) (order : Array Nat) : Array (Nat × Nat) := Id.run do
  let positive := cell.map Row.keptPlus
  let negative := cell.map (fun row ↦ pack order row.keptMinus)
  let mut result := #[]
  for (u, plus) in positive.zipIdx do
    for (v, minus) in negative.zipIdx do
      if u == v then
        result := result.push (plus, minus)
  return result

end TDCSG.Physics.RouteOverlap.Data

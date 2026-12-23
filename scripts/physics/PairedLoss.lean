/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.MarkerAnnuli
import TDCSG.Physics.LossCirculationData
import TDCSG.Physics.PairedLoss

open TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.Five.EvenMarkers
open TDCSG.Physics.PairedLoss TDCSG.Physics.LossCirculation.Data
open TDCSG.Physics.HiddenLocation.Crop (origin)

namespace PairedLossReplay

private def lostWord (r : Bool) (row : Row) : ByteArray :=
  if r then row.lostMinus else row.lostPlus

private def keptWord (r reversed : Bool) (row : Row) : ByteArray :=
  if r then
    if reversed then ⟨row.keptMinus.data.reverse⟩ else row.keptMinus
  else row.keptPlus

private def crop : IO (Array Row) := do
  let photos := walk #[67, 93] 18
  let some training := photos.find? (·.depth == 67)
    | throw (IO.userError "Missing depth-67 training snapshot")
  let some test := photos.find? (·.depth == 93)
    | throw (IO.userError "Missing depth-93 test snapshot")
  let centres := rows training 8
  let ports := hardware training centres 5
  unless centres.size == 191 && ports.size == 1391 do
    throw (IO.userError "The frozen training manifest changed")
  return physical .none (photograph test ports (rows test 13))

private def check : IO Unit := do
  let rs ← crop
  let lost (r : Bool) (x : Fin rs.size) := (lostWord r rs[x]).data
  let kept (r : Bool) (x : Fin rs.size) := (keptWord r true rs[x]).data
  for reversed in [false, true] do
    for r in [false, true] do
      let mut seen : Std.HashSet (Array UInt8 × Array UInt8) := {}
      for x in List.finRange rs.size do
        let (duplicate, new) := seen.containsThenInsert (lost r x, (keptWord r reversed rs[x]).data)
        if duplicate then
          throw (IO.userError s!"The route split is not injective for route {r}, reversed={reversed}")
        seen := new
  let ordinary := (List.range 4).toArray.map fun n ↦ (core lost 10 n).card
  unless ordinary == #[1069, 187, 9, 0] do
    throw (IO.userError "The ordinary packing bound-ten pruning certificate changed")
  let mut active : Finset (Fin rs.size) := Finset.univ
  let mut sizes := #[active.card]
  for _ in [:4] do
    active := peel lost 9 active
    sizes := sizes.push active.card
  let zero := Array.replicate 22 (0 : UInt8)
  let one : Array UInt8 := "0000111101001011110000".toList.toArray.map
    (fun c ↦ if c == '1' then 1 else 0)
  let c (l r : Array UInt8) := active.filter fun x ↦ lost false x == l && lost true x == r
  let c00 := c zero zero
  let c01 := c zero one
  let c10 := c one zero
  let c11 := c one one
  let cells := #[c00.card, c01.card, c10.card, c11.card]
  unless sizes == #[1069, 223, 47, 27, 27] && cells == #[9, 8, 8, 2] do
    throw (IO.userError "The pruning or cell certificate changed")
  let indices := (List.finRange rs.size).filter (fun x ↦ x ∈ active)
  let byCentre := indices.foldl (fun (m : Std.HashMap Cyc (Fin rs.size)) x ↦
    m.insert rs[x].centre x) {}
  let reflection (x : Fin rs.size) := byCentre.get? (origin - rs[x].centre)
  for x in indices do
    let some y := reflection x | throw (IO.userError "The core is not closed under reflection")
    unless reflection y == some x && kept true y == kept false x &&
        lost true y == lost false x && lost false y == lost true x do
      throw (IO.userError "The reflected loss or kept label changed")
  unless (oneSide (fun r (x : active) ↦ lost r x) one).card == 8 &&
      (otherRows (fun r (x : active) ↦ lost r x) one).card == 9 do
    throw (IO.userError "The rank certificate changed")
  let [u, v] := indices.filter (fun x ↦ x ∈ c11) | throw (IO.userError "Expected two rows in the indicated loss cell")
  unless reflection u == some v do
    throw (IO.userError "The last cell is not exchanged by reflection")
  let some a := indices.find? (fun x ↦ x ∈ c00 && rs[x].centre != origin)
    | throw (IO.userError "No noncentral all-zero row")
  let some b := reflection a | throw (IO.userError "No reflected all-zero row")
  let off ← (indices.filter (fun x ↦ x ∈ c01)).mapM fun x ↦ do
    let some y := reflection x | throw (IO.userError "No reflected off-diagonal row")
    return [x, y]
  let code := off ++ [[a, b, u, v]]
  let mut used : Std.HashSet (Fin rs.size) := {}
  let mut receivers : Std.HashSet (Array UInt8) := {}
  for support in code do
    unless support.countP (fun x ↦ lost false x == zero) * 2 == support.length &&
        support.countP (fun x ↦ lost false x == one) * 2 == support.length do
      throw (IO.userError "A lower-bound column has unbalanced lost labels")
    for x in support do
      let (duplicate, inserted) := used.containsThenInsert x
      let (collision, packed) := receivers.containsThenInsert (kept false x)
      unless !duplicate && !collision && (reflection x).any support.contains do
        throw (IO.userError "Lower-bound supports overlap or fail reflection invariance")
      used := inserted
      receivers := packed
  unless code.length == 9 && used.size == 20 do
    throw (IO.userError "The lower-bound basis changed")
  IO.println s!"Pruning sizes {sizes}; cells {cells}."
  IO.println s!"Bound-ten pruning sizes for ordinary packing {ordinary}."
  IO.println "Verified both route split injections for ordinary and reversed packing."
  IO.println "Verified core transpose, receiver alignment and two-row swap."
  IO.println "Verified nine reflected supports, balanced erased fibres and disjoint packed labels."

end PairedLossReplay

def main : IO Unit := PairedLossReplay.check

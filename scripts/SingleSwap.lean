/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.MarkerAnnuli
import TDCSG.Physics.LossCirculationData
import TDCSG.Physics.SingleSwapExamples

open TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.Five.EvenMarkers
open TDCSG.Physics.PairedLoss TDCSG.Physics.LossCirculation.Data
open TDCSG.Physics.HiddenLocation.Crop (origin)

namespace SingleSwapReplay

private def lostWord (r : Bool) (row : Row) : ByteArray :=
  if r then row.lostMinus else row.lostPlus

private def keptWord (r : Bool) (row : Row) : Array UInt8 :=
  if r then row.keptMinus.data.reverse else row.keptPlus.data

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


private def checkColumns {N : ℕ} (lost : Bool → Fin N → Array UInt8)
    (kept : Bool → Fin N → Array UInt8) (R : Fin N → Option (Fin N))
    (zero one : Array UInt8) (code : List (List (Fin N × ℚ))) (rows : ℕ) : IO Unit := do
  let mut used : Std.HashSet (Fin N) := {}
  let mut receiver : Std.HashSet (Array UInt8) := {}
  for column in code do
    for label in [zero, one] do
      let mass := ((column.filter (fun (x, _) ↦ lost false x == label)).map Prod.snd).sum
      unless mass == 1 / 2 do
        throw (IO.userError "A column does not have half its mass in each erased fibre")
    for (x, q) in column do
      let some y := R x | throw (IO.userError "A used row has no reflected partner")
      let (duplicate, used') := used.containsThenInsert x
      let (collision, receiver') := receiver.containsThenInsert (kept false x)
      unless q > 0 && !duplicate && !collision && column.contains (y, q) &&
          lost true y == lost false x && kept true y == kept false x do
        throw (IO.userError "Column overlap, amplitude symmetry or receiver alignment failed")
      used := used'
      receiver := receiver'
  unless used.size == rows do
    throw (IO.userError "Unexpected number of used rows")

private def check : IO Unit := do
  let rs ← crop
  let lost (r : Bool) (x : Fin rs.size) := (lostWord r rs[x]).data
  let kept (r : Bool) (x : Fin rs.size) := keptWord r rs[x]
  let all := List.finRange rs.size
  let sizes (bound : ℕ) := (List.range 5).toArray.map (fun n ↦ (core lost bound n).card)
  let active := core lost 9 4
  unless sizes 9 == #[1069, 223, 47, 27, 27] && sizes 10 == #[1069, 187, 9, 0, 0] do
    throw (IO.userError "The pruning histories changed")
  let zero := Array.replicate 22 (0 : UInt8)
  let one : Array UInt8 := "0000111101001011110000".toList.toArray.map
    (fun c ↦ if c == '1' then 1 else 0)
  let indices := all.filter (fun x ↦ x ∈ active)
  let cell (b c : Array UInt8) := indices.filter (fun x ↦ lost false x == b && lost true x == c)
  let c00 := cell zero zero
  let c01 := cell zero one
  let c10 := cell one zero
  let c11 := cell one one
  unless [c00.length, c01.length, c10.length, c11.length] == [9, 8, 8, 2] do
    throw (IO.userError "The four erased cells changed")
  let [u, v] := c11 | throw (IO.userError "The last cell is not one pair")
  let byCentre := indices.foldl (fun (m : Std.HashMap Cyc (Fin rs.size)) x ↦
    m.insert rs[x].centre x) {}
  let reflection (x : Fin rs.size) := byCentre.get? (origin - rs[x].centre)
  unless reflection u == some v && reflection v == some u do
    throw (IO.userError "The last pair is not exchanged")
  let p := kept false u
  let q := kept false v
  unless p != q do
    throw (IO.userError "The last pair has equal survivor labels")
  let swap (w : Array UInt8) := if w == p then q else if w == q then p else w
  let keptFixed (r : Bool) (x : Fin rs.size) := if r then swap (kept true x) else kept false x
  let reflectionFixed (x : Fin rs.size) :=
    if x == u || x == v then some x else reflection x
  for pack in [kept, keptFixed] do
    for r in [false, true] do
      let mut seen : Std.HashSet (Array UInt8 × Array UInt8) := {}
      for x in all do
        let (duplicate, new) := seen.containsThenInsert (lost r x, pack r x)
        if duplicate then
          throw (IO.userError "A split record is not injective")
        seen := new
  let mut plus : Std.HashSet (Array UInt8) := {}
  for x in indices do
    let (collision, more) := plus.containsThenInsert (kept false x)
    unless !collision do throw (IO.userError "The plus labels on the core collide")
    plus := more
    let some y := reflection x | throw (IO.userError "The core is not reflection-closed")
    let some z := reflectionFixed x | throw (IO.userError "The control is not reflection-closed")
    unless reflection y == some x && reflectionFixed z == some x &&
        lost true y == lost false x && lost false y == lost true x &&
        lost true z == lost false x && lost false z == lost true x &&
        kept true y == kept false x && keptFixed true z == kept false x &&
        ((keptFixed true x != kept true x) == (x == u || x == v)) do
      throw (IO.userError "The swap changed the core alignment or another row")
  let fixed00 := c00.filter (fun x ↦ reflection x == some x)
  let pairs00 ← c00.filterMapM fun x ↦ do
    let some y := reflection x | throw (IO.userError "Missing reflected 00 row")
    return if x.val < y.val then some (x, y) else none
  unless fixed00.length == 1 && pairs00.length == 4 do
    throw (IO.userError "The actual 00 reflection changed")
  let (x₀, x₁) :: (y₀, y₁) :: _ := pairs00 | throw (IO.userError "Need two distinct 00 pairs")
  let off ← c01.mapM fun x ↦ do
    let some y := reflection x | throw (IO.userError "Missing reflected off-diagonal row")
    return [(x, (1 / 2 : ℚ)), (y, 1 / 2)]
  let codeNine := off ++ [[(x₀, 1 / 4), (x₁, 1 / 4), (u, 1 / 4), (v, 1 / 4)]]
  let codeTen := off ++ [[(x₀, 1 / 4), (x₁, 1 / 4), (u, 1 / 2)],
    [(y₀, 1 / 4), (y₁, 1 / 4), (v, 1 / 2)]]
  unless codeNine.length == 9 && codeTen.length == 10 do
    throw (IO.userError "Logical column count changed")
  checkColumns lost kept reflection zero one codeNine 20
  checkColumns lost keptFixed reflectionFixed zero one codeTen 22
  let changed := all.countP (fun x ↦ keptFixed true x != kept true x)
  unless changed == 2 do throw (IO.userError "Expected exactly two changed rows in the full crop")
  IO.println s!"Bound-nine core sizes {sizes 9}; bound-ten sizes {sizes 10}."
  IO.println s!"A single receiver transposition changes {changed} minus rows, two on the core."
  IO.println "The 00 reflection has four pairs and one fixed row in both channels."
  IO.println "Both split injections and both exact rational mass certificates passed (9 and 10)."

end SingleSwapReplay

def main : IO Unit := SingleSwapReplay.check

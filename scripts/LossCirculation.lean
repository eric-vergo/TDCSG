/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.LossCirculationData
import TDCSG.Physics.LossCirculationChannel
import TDCSG.Physics.LossCirculationMatrix
import TDCSG.Physics.LossCirculationOrder

open scoped Matrix

open TDCSG.Five TDCSG.Five.GoldenTransfer
open TDCSG.Physics.LossCirculation TDCSG.Physics.LossCirculation.Data

#print axioms card_le_of_deletion_order
#print axioms card_le_of_exact_circuit
#print axioms card_le_of_tally
#print axioms exists_routeOf_of_disjoint
#print axioms flagged_recover_flag
#print axioms scaled_lossBranch_gram
#print axioms cellGram_rank_le
#print axioms sum_centered_eq_zero_iff
#print axioms periodic_match_eq

example : (tally ([0, 1, 1, 3] : List (Fin 4))).toArray = #[1, 2, 0, 1] := by decide

example : (lossBranch id (fun _ : Bool ↦ ()) false)ᴴ *
    lossBranch id (fun _ : Bool ↦ ()) false =
      Matrix.diagonal (fun x : Bool ↦ if x = false then 1 else 0) := by
  exact lossBranch_gram id _ (fun _ _ h ↦ congrArg Prod.fst h) false

private def name : Announcement → String
  | .none => "bare"
  | .plus => "+ marker"
  | .minus => "− marker"
  | .both => "both markers"

private def report (depth radius : Nat) (certificate : Bool)
    (announced : Announcement) (raw : Array Row) (expected : Nat) : IO Unit := do
  let rows := physical announced raw
  let g := graph announced rows
  let order := g.peel
  let some ceiling := g.checkOrder order | throw (IO.userError "Invalid deletion order")
  let cells := g.cells
  let witness := cells.largest.filterMap fun i ↦ rows[i]?
  let global := outputs announced rows
  let selected := outputs announced witness
  let size := witness.size
  if ceiling != expected || ceiling != size || size == 0 || global.lostKeptPlus != rows.size ||
      global.lostKeptMinus != rows.size || global.overlap != 0 || selected.plus != size || selected.minus != size ||
      selected.overlap != 0 then
    throw (IO.userError (s!"Unmatched certificate at {depth},{radius},{name announced}: " ++
      s!"{ceiling} vs {size}, image checks {repr global} / {repr selected}"))
  let addressCell := (graph announced raw).cells.largest.size
  IO.println (s!"{depth},{radius} {name announced}: photographed {raw.size}, physical {rows.size}, " ++
    s!"vertices {g.vertexCount}, cells {cells.count}, components {cells.components}, " ++
    s!"cycle rank {cells.count + cells.components - g.vertexCount}, " ++
    s!"degree ceiling {ceiling}, largest address cell {addressCell}, packed images {global.plus}+{global.minus}-{global.overlap}, " ++
    s!"witness images {selected.plus}+{selected.minus}-{selected.overlap}")
  if certificate then
    IO.println s!"  edge list {repr g.edges}"
    IO.println s!"  vertex deletion times {repr order}"
    IO.println s!"  maximum-cell row indices {repr cells.largest}"
    IO.println s!"  maximum-cell centres {repr (witness.map (address ·.centre))}"
  match markerConflict announced raw with
  | none =>
    if (depth, radius) == (134, 20) || (depth, radius) == (168, 24) then
      if announced != .none then throw (IO.userError "Missing marker conflict")
  | some (x, y) =>
    if x.whole != y.whole || x.marker announced == y.marker announced then
      throw (IO.userError "Invalid marker conflict")
    IO.println s!"  same bare word, unequal announced markers: {address x.centre} / {address y.centre}"

def main (args : List String) : IO Unit := do
  let (tests, certificate) ← match args with
    | [] => pure (crops, false)
    | ["--certificate", d, r] =>
      let criteria := (d.toNat?, r.toNat?)
      let selected := crops.filter fun (n, R) ↦ (some n, some R) == criteria
      if selected.isEmpty then throw (IO.userError "Choose one of the seven transfer crops")
      pure (selected, true)
    | _ => throw (IO.userError "Expected no arguments, or --certificate DEPTH RADIUS")
  let outer := tests.foldl (fun n c ↦ max n (c.2 + 5)) 13
  let snapshots := walk (#[67] ++ tests.map Prod.fst) outer
  let some training := snapshots.find? (·.depth == 67) |
    throw (IO.userError "Missing training snapshot")
  let ports := hardware training (rows training 8) 5
  let cutPlus := (split ports false).1.size
  let cutMinus := (split ports true).1.size
  if ports.size != 1391 || cutPlus != 22 || cutMinus != 22 then
    throw (IO.userError "The frozen hardware or the two loss disks changed")
  IO.println s!"{ports.size} ports and {cutPlus}/{cutMinus} erased offsets"
  for (d, r) in tests do
    let some photo := snapshots.find? (·.depth == d) | throw (IO.userError "Missing snapshot")
    let raw := photograph photo ports (rows photo r)
    let some i := crops.findIdx? (· == (d, r)) | throw (IO.userError "Missing crop index")
    let modes := #[Announcement.none, .plus, .minus, .both]
    let expected := referenceOptima[i]!
    for k in [:modes.size] do
      report d r certificate modes[k]! raw expected[k]!

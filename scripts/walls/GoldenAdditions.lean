/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.GoldenAdditions
import TDCSG.Physics.LossCirculationData

open TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.Five.GoldenAdditions
open TDCSG.Physics.LossCirculation.Data

namespace GoldenAdditionsReplay

private instance (p : Cyc) : Decidable (Allowed p) := by unfold Allowed; infer_instance

private structure Sample where
  centre : Cyc
  label : Bool
  occupied : Nat
  marked : Nat
  size : Nat
  extra : Bool
  trits : ByteArray

private def sample (s : Snapshot) (ports : Array Cyc) (x : Cyc) : Sample := Id.run do
  let w := word .finite s ports x
  let mut used := 0
  let mut marked := 0
  let mut n := 0
  for i in [:w.size] do
    if w[i]! != 0 then
      used := used ||| (1 <<< i)
      n := n + 1
      if w[i]! == 2 then marked := marked ||| (1 <<< i)
  return ⟨x, target x, used, marked, n, finiteMark 18 x, w⟩

private def extendsKey (a b : Sample) : Bool :=
  (a.occupied &&& b.occupied) == a.occupied && (a.occupied &&& b.marked) == a.marked

private def threshold (training : Array Sample) (bare : Bool) : IO Nat := do
  let mut best := 70
  let mut pairs := 0
  let mut witness := ""
  for a in training do
    if !a.label then continue
    for b in training do
      if b.label then continue
      let common := a.occupied &&& b.occupied
      if !bare && common &&& (a.marked ^^^ b.marked) != 0 then continue
      pairs := pairs + 1
      let mut shared := 0
      for i in [:a.trits.size] do
        if common.testBit i then shared := shared + 1
      let k := max a.size b.size - shared
      if k < best then
        best := k
        witness := s!"{address a.centre} {address b.centre} {a.size - shared} {b.size - shared}"
  IO.println s!"bare={bare} compatible={pairs} first={best} witness={witness}"
  return best

/-- Minimum addition budgets by label. One more than the port count means no match. -/
private structure Costs where
  no : Nat := 70
  yes : Nat := 70
  old : Option Nat := none

private def costs (training : Array Sample) (extra : Bool) (b : Sample) : Costs := Id.run do
  let mut c : Costs := {}
  for a in training do
    if extra && a.extra != b.extra then continue
    if extendsKey a b then
      let d := b.size - a.size
      if a.centre == b.centre then c := { c with old := some d }
      if a.label then c := { c with yes := min c.yes d }
      else c := { c with no := min c.no d }
  return c

private structure Score where
  unseen : Nat := 0
  unseenYes : Nat := 0
  conflict : Nat := 0
  conflictYes : Nat := 0
  fp : Nat := 0
  fn : Nat := 0
  oldUnseen : Nat := 0
  oldConflict : Nat := 0
  oldWrong : Nat := 0

private def score (bs : Array Sample) (cs : Array Costs) (k : Nat) : Score := Id.run do
  let mut s : Score := {}
  for b in bs, c in cs do
    let old := c.old.isSome.toNat
    if min c.no c.yes > k then
      s := { s with
        unseen := s.unseen + 1, unseenYes := s.unseenYes + b.label.toNat,
        oldUnseen := s.oldUnseen + old }
    else if max c.no c.yes ≤ k then
      s := { s with
        conflict := s.conflict + 1, conflictYes := s.conflictYes + b.label.toNat,
        oldConflict := s.oldConflict + old }
    else if (c.yes ≤ k) != b.label then
      s := { s with
        fp := s.fp + (!b.label).toNat, fn := s.fn + b.label.toNat,
        oldWrong := s.oldWrong + old }
  return s

private def digits (w : ByteArray) : String := String.join (w.toList.map toString)

private def dump (s : Snapshot) (ports : Array Cyc) (bs : Array Sample) (cs : Array Costs)
    (missing : Array Cyc) : IO Unit := do
  let audit := photograph s ports (bs.map (·.centre))
  for x in missing do IO.println s!"absent-target\t{address x}"
  IO.println ("centre\ttarget\tkey\tno\tyes\twhole\tlostPlus\tlostMinus\t" ++
    "keptPlus\tkeptMinus\tmarkPlus\tmarkMinus")
  for b in bs, c in cs, r in audit do
    if r.centre != b.centre then throw (IO.userError "Row mismatch")
    IO.println (s!"{address r.centre}\t{b.label}\t{digits b.trits}\t{c.no}\t{c.yes}\t" ++
      s!"{digits r.whole}\t{digits r.lostPlus}\t{digits r.lostMinus}\t{digits r.keptPlus}\t" ++
      s!"{digits r.keptMinus}\t{digits r.markPlus}\t{digits r.markMinus}")

private def audit (s : Snapshot) (radius : Nat) (training : Array Sample)
    (ports routes : Array Cyc) (exportRows : Bool) : IO Unit := do
  let bs := (rows s radius).map (sample s ports)
  let desired := targetCrop radius
  let missing := desired.filter fun q ↦ !s.sites.contains q
  if desired.size != (bs.filter (·.label)).size + missing.size then
    throw (IO.userError "Target count mismatch")
  let cs := bs.map (costs training false)
  let old := cs.filterMap (·.old)
  if old.size != training.size then throw (IO.userError "Lost a training key")
  if exportRows then return ← dump s routes bs cs missing
  let largest := old.foldl max 0
  let added := (Array.range (largest + 1)).map fun i ↦ (old.filter (· == i)).size
  let mut mixed := 0
  let mut labels : Std.HashMap ByteArray (Nat × Nat) := {}
  for b in bs do
    let (no, yes) := labels.getD b.trits (0, 0)
    labels := labels.insert b.trits (no + (!b.label).toNat, yes + b.label.toNat)
  for (_, (no, yes)) in labels do mixed := mixed + min no yes
  IO.println (s!"depth={s.depth} radius={radius} rows={bs.size} target={desired.size} " ++
    s!"missing={missing.size} minimumErrors={mixed} oldAdditions={added}")
  if s.depth == 84 then
    let some i := training.find? (·.centre == inside) | throw (IO.userError "Missing inside")
    let some o := training.find? (·.centre == outside) | throw (IO.userError "Missing outside")
    let some b := bs.find? (·.centre == outside) | throw (IO.userError "Lost outside")
    if !extendsKey i b || !extendsKey o b then throw (IO.userError "Missing conflict")
    for p in ports, j in [:ports.size] do
      if b.occupied.testBit j then
        IO.println (s!"  offset={address p} positive={i.occupied.testBit j} " ++
          s!"negative={o.occupied.testBit j} marked={b.marked.testBit j}")
  for extra in [false, true] do
    let tests := if extra then bs.map (costs training true) else cs
    for k in [0, 1, 2, 6, 69] do
      let a := score bs tests k
      if s.depth == 84 && radius == 12 && !extra && k == 6 then
        if #[bs.size, missing.size, mixed, a.unseen, a.conflict, a.fp, a.fn, a.oldConflict] !=
            #[773, 117, 3, 122, 25, 7, 2, 9] then throw (IO.userError "Depth-84 regression")
      if k ≥ largest && (a.oldWrong != 0 || a.oldUnseen != 0) then
        throw (IO.userError "Failed to retain a training row")
      IO.println (s!"  {extra} {k} {a.unseen} {a.unseenYes} {a.conflict} {a.conflictYes} " ++
        s!"{a.fp} {a.fn} {a.oldUnseen} {a.oldConflict} {a.oldWrong}")
  (← IO.getStdout).flush

def replay (args : List String) : IO Unit := do
  let (tests, exportRows) ← match args with
    | [] => pure (crops, false)
    | ["--rows", d, r] => do
      let some n := d.toNat? | throw (IO.userError "Expected a natural depth")
      let some radius := r.toNat? | throw (IO.userError "Expected a natural radius")
      if n < 67 || radius < 8 then throw (IO.userError "Use depth ≥ 67 and radius ≥ 8")
      pure (#[(n, radius)], true)
    | _ => throw (IO.userError "Use GoldenAdditions.lean [--rows depth radius]")
  let photos := walk (#[67] ++ tests.map Prod.fst) (tests.foldl (fun r p ↦ max r (p.2 + 5)) 13)
  let some s := photos[0]? | throw (IO.userError "Missing training photo")
  let centres := rows s 8
  let ports := hardware s centres 1
  let routes := hardware s centres 5
  let training := centres.map (sample s ports)
  if centres.size != 191 || ports.size != 69 || routes.size != 1391 then
    throw (IO.userError "Unexpected hardware")
  let evenPorts := ports.filter fun p ↦ classOne (Cyc.right + p)
  if evenPorts.size != 9 || !ports.all (fun p ↦ decide (Allowed p)) then
    throw (IO.userError "Unexpected offset residue")
  if !exportRows then
    if (← threshold training false) != 2 || (← threshold training true) != 0 then
      throw (IO.userError "Changed pair distance")
    IO.println "extra k unseen unseenYes conflict conflictYes FP FN oldUnseen oldConflict oldWrong"
  for (d, r) in tests do
    let some photo := photos.find? (·.depth == d) | throw (IO.userError "Missing test photo")
    audit photo r training ports routes exportRows

end GoldenAdditionsReplay

def main : List String → IO Unit := GoldenAdditionsReplay.replay

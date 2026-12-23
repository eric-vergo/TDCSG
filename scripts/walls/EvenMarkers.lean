/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.Walls.EvenMarkers
import TDCSG.Physics.LossCirculationData

open TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.Five.GoldenAdditions
open TDCSG.Five.EvenMarkers
open TDCSG.Physics.HiddenLocation.Crop (origin)
open TDCSG.Physics.LossCirculation.Data

namespace EvenMarkersReplay

private structure Sample where
  centre : Cyc
  target : Bool
  key : ByteArray
  occupied : Nat
  marked : Nat
  size : Nat

private def sample (s : Snapshot) (ports : Array Cyc) (x : Cyc) : Sample := Id.run do
  let key := word .finite s ports x
  let mut occupied := 0
  let mut marked := 0
  let mut size := 0
  for i in [:key.size] do
    if key[i]! != 0 then
      occupied := occupied ||| (1 <<< i)
      size := size + 1
      if key[i]! == 2 then marked := marked ||| (1 <<< i)
  return ⟨x, GoldenTransfer.target x, key, occupied, marked, size⟩

private def Sample.cost (a b : Sample) : Option Nat :=
  if a.occupied &&& b.occupied == a.occupied && a.occupied &&& b.marked == a.marked then
    some (b.size - a.size)
  else none

private def firstConflict (training : Array Sample) (portCount : Nat) : Nat := Id.run do
  let mut best := portCount + 1
  for a in training do
    if !a.target then continue
    for b in training do
      if b.target then continue
      let common := a.occupied &&& b.occupied
      if common &&& (a.marked ^^^ b.marked) != 0 then continue
      let shared := (Array.range portCount).countP (common.testBit ·)
      best := min best (max a.size b.size - shared)
  return best

/-- The minimum cost by target label and the cost of extending the same
centre's old key. A sentinel exceeding the port count means no match. -/
private structure Costs where
  no : Nat
  yes : Nat
  old : Option Nat := none

private def costs (training : Array Sample) (portCount : Nat) (b : Sample) : Costs := Id.run do
  let mut c : Costs := ⟨portCount + 1, portCount + 1, none⟩
  for a in training do
    if let some d := a.cost b then
      if a.centre == b.centre then c := { c with old := some d }
      if a.target then c := { c with yes := min c.yes d }
      else c := { c with no := min c.no d }
  return c

private structure Score where
  unseen : Nat := 0
  unseenTargets : Nat := 0
  unseenKeys : Std.HashSet ByteArray := {}
  conflict : Nat := 0
  conflictTargets : Nat := 0
  falsePos : Nat := 0
  falseNeg : Nat := 0
  oldConflict : Nat := 0

private def score (bs : Array Sample) (cs : Array Costs) (k : Nat) : Score := Id.run do
  let mut s : Score := {}
  for b in bs, c in cs do
    if min c.no c.yes > k then
      s := { s with
        unseen := s.unseen + 1
        unseenTargets := s.unseenTargets + b.target.toNat
        unseenKeys := s.unseenKeys.insert b.key }
    else if max c.no c.yes ≤ k then
      s := { s with
        conflict := s.conflict + 1
        conflictTargets := s.conflictTargets + b.target.toNat
        oldConflict := s.oldConflict + c.old.isSome.toNat }
    else if decide (c.yes ≤ k) != b.target then
      s := { s with
        falsePos := s.falsePos + (!b.target).toNat
        falseNeg := s.falseNeg + b.target.toNat }
  return s

private def stats (ss : Array Sample) : Nat × Nat := Id.run do
  let mut groups : Table := {}
  for s in ss do
    let (no, yes) := groups.getD s.key (0, 0)
    groups := groups.insert s.key (no + (!s.target).toNat, yes + s.target.toNat)
  return (groups.size, groups.fold (fun total _ (no, yes) ↦ total + min no yes) 0)

private def digits (w : ByteArray) : String := String.join (w.toList.map toString)

private def dump (loss : Array Row) (base even : Array Sample)
    (baseCosts evenCosts : Array Costs) (missing : Array Cyc) : IO Unit := do
  for x in missing do IO.println s!"absent-target\t{address x}"
  IO.println ("centre\ttarget\tbaseKey\tbaseNo\tbaseYes\tevenKey\tevenNo\tevenYes\t" ++
    "whole\tlostPlus\tlostMinus\tkeptPlus\tkeptMinus\tmarkPlus\tmarkMinus")
  for r in loss, a in base, b in even, ca in baseCosts, cb in evenCosts do
    if r.centre != a.centre || a.centre != b.centre then throw (IO.userError "Row mismatch")
    IO.println (s!"{address r.centre}\t{a.target}\t{digits a.key}\t{ca.no}\t{ca.yes}\t" ++
      s!"{digits b.key}\t{cb.no}\t{cb.yes}\t{digits r.whole}\t{digits r.lostPlus}\t" ++
      s!"{digits r.lostMinus}\t{digits r.keptPlus}\t{digits r.keptMinus}\t" ++
      s!"{digits r.markPlus}\t{digits r.markMinus}")

private def audit (s : Snapshot) (r : Nat) (base even routes : Array Cyc)
    (baseTraining evenTraining : Array Sample) (exportRows : Bool) : IO Unit := do
  let centres := rows s r
  let wanted := targetCrop r
  let missing := wanted.filter (!s.sites.contains ·)
  let baseRows := centres.map (sample s base)
  let evenRows := centres.map (sample s even)
  let baseCosts := baseRows.map (costs baseTraining base.size)
  let evenCosts := evenRows.map (costs evenTraining even.size)
  let loss := photograph s routes centres
  if (baseRows.countP (·.target)) + missing.size != wanted.size then
    throw (IO.userError "Target count mismatch")
  if exportRows then return ← dump loss baseRows evenRows baseCosts evenCosts missing

  let bareCount := (physical .none loss).size
  IO.println (s!"depth={s.depth} radius={r} global={s.count} rows={centres.size} " ++
    s!"targets={wanted.size} absent={missing.size} wholeBare={bareCount}")
  for (name, ports, training, bs, cs) in
      [("base", base, baseTraining, baseRows, baseCosts), ("even", even, evenTraining, evenRows, evenCosts)] do
    let additions := cs.filterMap (·.old)
    if additions.size != training.size then throw (IO.userError "A training key failed to persist")
    let largest := additions.foldl max 0
    let histogram := (Array.range (largest + 1)).map (fun k ↦ additions.countP (· == k))
    let (distinct, minWrong) := stats bs
    IO.println s!"  {name} distinctKeys={distinct} minimumForcedErrors={minWrong} oldAdditions={histogram}"
    for k in ([1, 6, largest, ports.size].eraseDups) do
      let a := score bs cs k
      IO.println (s!"    k={k} unseen={a.unseen} unseenKeys={a.unseenKeys.size} " ++
        s!"unseenTargets={a.unseenTargets} conflicts={a.conflict} conflictTargets={a.conflictTargets} " ++
        s!"FP={a.falsePos} FN={a.falseNeg} oldConflicts={a.oldConflict}")
      if s.depth == 84 && r == 12 && name == "base" && k == 6 &&
          #[a.unseen, a.conflict, a.falsePos, a.falseNeg, a.oldConflict, bareCount] !=
            #[122, 25, 7, 2, 9, 773] then
        throw (IO.userError "Depth-84 baseline changed")
      if s.depth == 84 && r == 12 && name == "even" && k == 7 &&
          #[largest, distinct, minWrong, a.unseen, a.conflict, a.falsePos, a.falseNeg, a.oldConflict] !=
            #[7, 671, 0, 154, 13, 6, 3, 2] then
        throw (IO.userError "Depth-84 marked comparison changed")
    let some insideOld := training.find? (·.centre == inside) | throw (IO.userError "Missing inside")
    let some outsideOld := training.find? (·.centre == outside) | throw (IO.userError "Missing outside")
    let some outsideNow := bs.find? (·.centre == outside) | throw (IO.userError "Lost outside")
    let costPair := (insideOld.cost outsideNow, outsideOld.cost outsideNow)
    IO.println s!"    outside row costs from the two old witnesses {costPair}"
    if name == "even" && costPair.1.isSome then throw (IO.userError "Unexpected marked match")
  (← IO.getStdout).flush

def replay (args : List String) : IO Unit := do
  let (tests, exportRows) ← match args with
    | [] => pure (crops, false)
    | ["--rows", d, r] => do
      let some depth := d.toNat? | throw (IO.userError "Expected a natural depth")
      let some radius := r.toNat? | throw (IO.userError "Expected a natural radius")
      if depth < 67 || radius < 8 then throw (IO.userError "Use depth ≥ 67 and radius ≥ 8")
      pure (#[(depth, radius)], true)
    | _ => throw (IO.userError "Use EvenMarkers.lean [--rows depth radius]")
  let photos := walk (#[67] ++ tests.map Prod.fst) (tests.foldl (fun r p ↦ max r (p.2 + 5)) 13)
  let some training := photos[0]? | throw (IO.userError "Missing training snapshot")
  let centres := rows training 8
  let base := hardware training centres 1
  let routes := hardware training centres 5
  let candidates := routes.filter fun p ↦ decide (Eligible p) && (weight p / 2) % 5 == 2
  let separates (p : Cyc) := [p, origin - p].any fun d ↦
    training.sites.contains (inside + d) && training.sites.contains (outside + d) &&
      finiteMark 17 (inside + d) && !finiteMark 17 (outside + d)
  let options := candidates.filter separates
  if options[0]? != some offset || options.size != 2 || centres.size != 191 ||
      base.size != 69 || routes.size != 1391 || base.contains offset ||
      base.contains (origin - offset) || !routes.contains (origin - offset) then
    throw (IO.userError "Training hardware changed")
  let even := base.push offset |>.push (origin - offset)
  let baseTraining := centres.map (sample training base)
  let evenTraining := centres.map (sample training even)
  if !exportRows then
    for (ports, samples) in [(base, baseTraining), (even, evenTraining)] do
      IO.println s!"ports={ports.size} first training conflict={firstConflict samples ports.size}"
    IO.println s!"eligible representatives={candidates.size} separating representatives={options.map address}"
  for (d, r) in tests do
    let some photo := photos.find? (·.depth == d) | throw (IO.userError "Missing test snapshot")
    audit photo r base even routes baseTraining evenTraining exportRows

end EvenMarkersReplay

def main : List String → IO Unit := EvenMarkersReplay.replay

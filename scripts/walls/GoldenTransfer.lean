/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.GoldenTransfer
import TDCSG.Walls.GoldenTransferData

open TDCSG.Five TDCSG.Five.Cyc TDCSG.Five.GoldenTransfer
open TDCSG.Physics.HiddenLocation.Crop (erased origin re2)

#print axioms parallel_source
#print axioms first_parallel_boundary
#print axioms depth_cut

example : (100 : ℤ) ≤ ⌊(100 : ℝ) - 1/3⌋ + 1 := by
  exact (depth_cut (n := 100) (ε := 1/3) (by norm_num) (by norm_num) (by norm_num)
    (cost := 0) (padding := 1)).mpr (by norm_num)

example : ¬(100 : ℤ) + 1 ≤ ⌊(100 : ℝ) - 1/3⌋ + 1 := by
  exact fun h ↦ (by norm_num : ¬1 + (if (0 : ℝ) < 1/3 then 1 else 0) ≤ 1)
    ((depth_cut (n := 100) (ε := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (cost := 1) (padding := 1)).mp h)

example : !target origin = true := by decide

namespace GoldenTransferReplay

private def readingName : Reading → String
  | .bare => "bare"
  | .finite => "stage17"
  | .limit => "limit"

private def compact (word : ByteArray) : String :=
  String.join (word.toList.map toString)

private def marksOnly (word : ByteArray) : ByteArray :=
  word.foldl (fun out b ↦ out.push (if b == 2 then 1 else 0))
    (ByteArray.emptyWithCapacity word.size)

private def lessons : Array (Nat × Nat) :=
  #[(67, 8), (67, 12), (84, 12), (100, 16), (134, 8), (134, 20), (168, 24)]

private def classScore (scope : String) (reading : Reading) (table : Table) (photo : Snapshot)
    (ports centres : Array Cyc) (outside : Std.HashSet Cyc) : IO Unit := do
  let mut unknown := 0
  let mut unknownTarget := 0
  let mut unknownKeys : Std.HashSet ByteArray := {}
  let mut literalUnknown := 0
  let mut fp := 0
  let mut fn := 0
  for x in centres do
    let expected := target x
    let key := word reading photo ports x
    match table.lookup key with
    | none =>
      unknown := unknown + 1
      unknownKeys := unknownKeys.insert key
      if expected then unknownTarget := unknownTarget + 1
    | some predicted =>
      if outside.contains x then literalUnknown := literalUnknown + 1
      if predicted && !expected then fp := fp + 1
      if !predicted && expected then fn := fn + 1
  IO.println (s!"  class {scope} {readingName reading} {unknown} {unknownTarget} {fp} {fn} " ++
    s!"{unknown + literalUnknown} {unknownKeys.size}")

private def routeScore (reading : Reading) (dict : Dictionary) (photo : Snapshot)
    (ports centres : Array Cyc) : IO Unit := do
  let mut unknown := 0
  let mut ambiguous := 0
  let mut correct := 0
  let mut wrongRow := 0
  let mut wrongRouteOnly := 0
  let mut witness := ""
  let mut received : Std.HashMap ByteArray Nat := {}
  let mut cells : Std.HashMap (ByteArray × ByteArray) Nat := {}
  let mut leaked : Std.HashMap (ByteArray × ByteArray × ByteArray × ByteArray) Nat := {}
  let (lostA, keptA) := split ports false
  let (lostB, keptB) := split ports true
  let mut fibresA : Std.HashMap ByteArray Nat := {}
  let mut fibresB : Std.HashMap ByteArray Nat := {}
  let commonPorts := ports.filter fun q ↦ !erased false q && !erased true q
  let mut common : Std.HashMap ByteArray Nat := {}
  for x in centres do
    let eA := word .bare photo lostA x
    let eB := word .bare photo lostB x
    let kA := word reading photo keptA x
    let kB := word reading photo keptB x
    fibresA := fibresA.insert eA (fibresA.getD eA 0 + 1)
    fibresB := fibresB.insert eB (fibresB.getD eB 0 + 1)
    cells := cells.insert (eA,eB) (cells.getD (eA,eB) 0 + 1)
    let mA := marksOnly kA
    let mB := marksOnly kB
    let key := (eA,eB,mA,mB)
    leaked := leaked.insert key (leaked.getD key 0 + 1)
    if reading == .bare then
      let commonWord := word .bare photo commonPorts x
      common := common.insert commonWord (common.getD commonWord 0 + 1)
    for (route, key) in [(false, kA), (true, kB)] do
      received := received.insert key (received.getD key 0 + 1)
      match (dict.getD key #[]).toList with
      | [] => unknown := unknown + 1
      | [(row,r)] =>
        if row != x then
          wrongRow := wrongRow + 1
          if witness.isEmpty then
            witness := s!"  first wrong {address x} {route} -> {address row} {r}"
        else if r != route then wrongRouteOnly := wrongRouteOnly + 1
        else correct := correct + 1
      | _ => ambiguous := ambiguous + 1
  let maxFiber (f : Std.HashMap ByteArray Nat) := f.fold (fun n _ c ↦ max n c) 0
  let sizes := #[fibresA.size, maxFiber fibresA, fibresB.size, maxFiber fibresB,
    cells.size, cells.fold (fun n _ c ↦ max n c) 0,
    leaked.size, leaked.fold (fun n _ c ↦ max n c) 0]
  let collisions := received.fold (fun n _ c ↦ n + if c > 1 then c else 0) 0
  IO.println (s!"  route {readingName reading} {unknown} {ambiguous} {correct} {wrongRow} " ++
    s!"{wrongRouteOnly} {received.size} {collisions}")
  IO.println s!"  fibres {readingName reading} {sizes}"
  if reading == .bare then
    IO.println s!"  common ports {commonPorts.size}, words {common.size}, max fibre {maxFiber common}"
  if !witness.isEmpty then IO.println witness

private def traceFloor (q : Cyc) : Int := Id.run do
  let (a, b) := re2 q
  let mut n := a + 1618 * b / 1000
  while !nonnegCheck (a - n) b do n := n - 1
  while nonnegCheck (a - n - 1) b do n := n + 1
  return n

private def bin (q : Cyc) : Int × Int :=
  (traceFloor q, traceFloor q.mulZetaInv)

private def outsideHardware (photo : Snapshot) (radius : Nat)
    (centres ports : Array Cyc) : Std.HashSet Cyc := Id.run do
  let mut bins : Std.HashMap (Int × Int) (Array Cyc) := {}
  for y in rows photo (radius + 1) do
    let key := bin y
    bins := bins.insert key ((bins.getD key #[]).push y)
  let known := Std.HashSet.ofArray ports
  let mut outside : Std.HashSet Cyc := {}
  for x in centres do
    let (u,v) := bin x
    let around := [-2, -1, 0, 1, 2]
    if around.any (fun i ↦ around.any fun j ↦
        (bins.getD (u+i,v+j) #[]).any fun y ↦
          inDisk 1 x y && !known.contains (y-x)) then
      outside := outside.insert x
  return outside

private def census (snapshot : Snapshot) (radius : Nat) (centres : Array Cyc)
    (outside : Std.HashSet Cyc) (routePorts : Array Cyc) : IO Unit := do
  let desired := targetCrop radius
  let missing := desired.filter fun q ↦ !snapshot.sites.contains q
  let newMissing := missing.filter fun q ↦ !(inDisk 8 origin q)
  let outer := rows snapshot (radius + 5)
  let discrepant := outer.filter fun q ↦ snapshot.finiteMarks.contains q !=
    snapshot.limitMarks.contains q
  let earlyDiscrepancy := outer.filter fun q ↦ finiteMark 5 q != snapshot.limitMarks.contains q
  let oldSites := centres.filter (inDisk 8 origin)
  IO.println (s!"{snapshot.depth} {radius}: global {snapshot.count}, rows {centres.size}, " ++
    s!"old disk {oldSites.size}, class one {(centres.filter classOne).size}, " ++
    s!"target {desired.size}, missing {missing.size}, new missing {newMissing.size}, " ++
    s!"mark differences {discrepant.size} (stage 5: {earlyDiscrepancy.size}), " ++
    s!"outside radius-one hardware {outside.size}")
  let (eA, _) := split routePorts false
  let (eB, _) := split routePorts true
  if eA.size != eB.size then throw (IO.userError "Reflected routes have unequal word lengths")

private def dump (photo : Snapshot) (radius : Nat) (centres classifierPorts routePorts : Array Cyc)
    (dict : Dictionary) : IO Unit := do
  for (offset, i) in classifierPorts.toList.zipIdx do
    IO.println s!"classifier-port\t{i}\t{address offset}"
  for (offset, i) in routePorts.toList.zipIdx do
    let keepA := (split #[offset] false).1.isEmpty
    let keepB := (split #[offset] true).1.isEmpty
    IO.println s!"route-port\t{i}\t{address offset}\t{keepA}\t{keepB}"
  for x in targetCrop radius do
    if !photo.sites.contains x then IO.println s!"absent-target\t{address x}"
  for route in [false, true] do
    let (lost, kept) := split routePorts route
    for x in centres do
      let e := word .bare photo lost x
      let k := word .finite photo kept x
      let classifier := word .finite photo classifierPorts x
      let candidates := (dict.getD k #[]).map fun (q,r) ↦ s!"{address q},{r}"
      IO.println (s!"row\t{address x}\t{route}\t{target x}\t{compact classifier}\t{compact e}\t" ++
        s!"{compact k}\t{candidates}")

def replay (args : List String) : IO Unit := do
  let (tests, dumpRows) ← match args with
    | [] => pure (lessons, false)
    | [mode, d, r] => do
      if mode != "--rows" && mode != "--score" then
        throw (IO.userError "Use GoldenTransfer.lean [--score|--rows depth radius]")
      let some d := d.toNat? | throw (IO.userError "Expected a natural depth")
      let some r := r.toNat? | throw (IO.userError "Expected a natural radius")
      if d < 67 || r < 8 then throw (IO.userError "Use depth ≥ 67 and radius ≥ 8")
      pure (#[(d,r)], mode == "--rows")
    | _ => throw (IO.userError "Use GoldenTransfer.lean [--score|--rows depth radius]")
  let outer := tests.foldl (fun r p ↦ max r (p.2 + 5)) 13
  let snapshots := walk (#[67] ++ tests.map Prod.fst) outer
  let some training := snapshots.find? (fun photo ↦ photo.depth == 67) |
    throw (IO.userError "Missing training snapshot")
  let trainingRows := rows training 8
  let classPorts := hardware training trainingRows 1
  let routePorts := hardware training trainingRows 5
  let observers : List Reading := [.bare, .finite, .limit]
  let tables := observers.map fun reading ↦
    (reading, train reading training classPorts trainingRows,
      trainRoutes reading training routePorts trainingRows)
  if !dumpRows then
    IO.println (s!"Training rows {trainingRows.size}, classifier ports {classPorts.size}, " ++
      s!"route ports {routePorts.size}, erased {(split routePorts false).1.size} per route")
  for (depth, radius) in tests do
    let some photo := snapshots.find? (fun photo ↦ photo.depth == depth) |
      throw (IO.userError "Missing test snapshot")
    let centres := rows photo radius
    if dumpRows then
      dump photo radius centres classPorts routePorts
        (trainRoutes .finite training routePorts trainingRows)
    else
      let outside := outsideHardware photo radius centres classPorts
      census photo radius centres outside routePorts
      for (reading, classTable, routeTable) in tables do
        classScore "all" reading classTable photo classPorts centres outside
        if radius > 8 then
          classScore "outer" reading classTable photo classPorts
            (centres.filter fun q ↦ !inDisk 8 origin q) outside
        if reading != .limit then routeScore reading routeTable photo routePorts centres
    (← IO.getStdout).flush

end GoldenTransferReplay

def main : List String → IO Unit := GoldenTransferReplay.replay

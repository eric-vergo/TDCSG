/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import Comparator.FiveDisk.Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import TDCSGFigures.Data.Films.Proof
import TDCSGFigures.Data.Films.Survey
import TDCSG.CriticalRadius.LensBranch
import TDCSG.CriticalRadius.RotationCentresSeven
import TDCSG.CriticalRadius.SevenFrontier
import TDCSG.CriticalRadius.Statements
import TDCSG.CriticalRadius.SwitchGraph
import TDCSG.CriticalRadius.Ten
import TDCSG.CriticalRadius.UniformUpperBound
import TDCSG.InfiniteOrder.Statements
import TDCSG.Supercritical.Height
import TDCSG.Suspension.Partial
import TDCSG.Tensor.CapacitySynthesisMixed

/-!
# The proof tree of the film is that of the proof

The film of the chapter on checking the proof draws a tree of statements,
`TDCSGFigures.Films.Proof.nodes` and `edges`, in a library that does not import the proof. The build
of this file stops with an error unless

* every declaration of `nodes` is a theorem of the proof;
* `edges` are the uses among them: the statement `i` uses the statement `j` when its proof term
  reaches the proof of `j` through declarations of this repository that are not in the list;
* the main theorem depends on the axioms of `axioms` and no others;
* the definitions of this repository in its statement are those of `toTrust`;
* every theorem that the map of critical radii names exists, and so does every theorem of `cited`,
  to which the data files of the other films refer.
-/

open Lean Elab Command TDCSGFigures.Films

namespace TDCSGExamples.ProofTree

/-- Whether the declaration is of this repository, by its module. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => match env.header.moduleNames[i.toNat]!.getRoot with
    | `TDCSG | `Comparator => true
    | _ => false
  | none => false

/-- The members of `stops` that the proof of `root` reaches through declarations of this repository
outside `stops`. -/
partial def uses (env : Environment) (stops : NameSet) (root : Name) : NameSet := Id.run do
  let mut found : NameSet := {}
  let mut seen : NameSet := NameSet.empty.insert root
  let mut todo := #[root]
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    let some info := env.find? n | continue
    for m in info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map
        (·.getUsedConstants)).getD #[] do
      if seen.contains m || !isOurs env m then continue
      seen := seen.insert m
      if stops.contains m then found := found.insert m else todo := todo.push m
  return found

/-- The uses among the statements `ns`, by their numbers. -/
def usesAmong (env : Environment) (ns : List Name) : List (Nat × Nat) :=
  let stops := ns.foldl (·.insert ·) ({} : NameSet)
  (List.range ns.length).flatMap fun i =>
    let us := uses env stops (ns.getD i .anonymous)
    (List.range ns.length).filterMap fun j =>
      if us.contains (ns.getD j .anonymous) then some (i, j) else none

/-- The theorems of the proof to which the data files of the films refer for a statement that holds
beyond the data. -/
def cited : List Name :=
  [`TDCSG.CriticalRadius.finite_GG_eight_of_lt,
    `TDCSG.CriticalRadius.infinite_GG_iff_exists_infinite_switchCluster,
    `TDCSG.CriticalRadius.infinite_orbit_zero_five, `TDCSG.CriticalRadius.infinite_orbit_zero_ten,
    `TDCSG.CriticalRadius.mem_orbit_pStar_eight_pow, `TDCSG.InfiniteOrder.Statements.orderOf_five,
    `TDCSG.Supercritical.superRadius_eq_of_admissible_equal,
    `TDCSG.Suspension.Partial.eight_rotation, `TDCSG.Suspension.Partial.twelve_rotation,
    `TDCSG.Ten.applyWord_word₁, `TDCSG.Ten.applyWord_word₂, `TDCSG.Ten.applyWord_word₃,
    `TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.first_halfTurn]

run_cmd do
  let env := (← getEnv).setExporting false
  let ns := Proof.nodes.map (·.decl)
  for n in ns do
    let some (.thmInfo _) := env.find? n | throwError "{n} is no theorem"
  let us := usesAmong env ns
  unless us == Proof.edges do throwError "the uses are {us}"
  let axs ← liftCoreM <| collectAxioms (ns.headD .anonymous)
  unless axs.all Proof.axioms.contains && Proof.axioms.all axs.contains do
    throwError "the axioms are {axs}"
  let some main := env.find? (ns.headD .anonymous) | throwError "no main theorem"
  let mut trust := #[ns.headD .anonymous]
  let mut k := 0
  let mut next := main.type.getUsedConstants
  while k < 100 do
    k := k + 1
    let new := next.filter fun n => isOurs env n && !trust.contains n && !n.isInternalDetail
    if new.isEmpty then break
    trust := trust ++ new
    next := new.flatMap fun n =>
      ((env.find? n).bind (·.value? (allowOpaque := true))).elim #[] (·.getUsedConstants)
  unless trust.toList.toString == Proof.toTrust.toString do throwError "to read: {trust}"
  let named : List Survey.Status := (Survey.exactRadii ++ Survey.curveSq).map (·.status) ++
    Survey.curveBounds.map (·.2) ++ cited.map .proved ++
    [Survey.sevenInterval.1.2, Survey.sevenInterval.2.2]
  for s in named do
    if let .proved n := s then
      let some (.thmInfo _) := env.find? n | throwError "{n} is no theorem"

end TDCSGExamples.ProofTree

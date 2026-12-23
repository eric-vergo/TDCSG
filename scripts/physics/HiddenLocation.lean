/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.HiddenLocation
import TDCSG.Physics.HiddenLocationBounds
import TDCSG.Physics.HiddenLocationCrop

open TDCSG.Five TDCSG.Physics.HiddenLocation

#print axioms injective_marked
#print axioms coherent_on_image
#print axioms packed_on_image
#print axioms decoded_entries
#print axioms decoded_eq_of_common
#print axioms compression_rank_le
#print axioms card_le_of_support_cover

open scoped ComplexConjugate in
example (a : Bool → ℂ) (ha : ∑ s, a s * conj (a s) = 1)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3) :
    (∑ s : Bool, packed a (fun t _ ↦ t) (fun t z ↦ (t, z)) ρ (s, x) (s, y)) =
      ρ x y :=
  decoded_eq_of_common a (fun t _ ↦ t) (fun t z ↦ (t, z)) (fun _ _ h ↦ h) ha ρ x y
    (fun _ ↦ rfl)

namespace HiddenLocationCheck

open TDCSG.Physics.HiddenLocation.Crop

private def check (claim : Bool) (message : String) : IO Unit := do
  if !claim then throw (IO.userError message)

private def unique [BEq X] (xs : Array X) : Bool :=
  xs.all fun x ↦ xs.count x == 1

private def common (obs : Array Observation) (xs : Array Cyc) : Bool :=
  xs.all fun x ↦ #[false, true].all fun s ↦
    (obs.filter (fun o ↦ o.row == x && o.route == s)).size == 1 &&
      (obs.filter (fun o ↦ xs.contains o.row && o.route == s)).all fun o ↦
        (obs.filter (fun p ↦ p.row == x && p.route == s)).any (·.lost == o.lost)

private def countHits (a b : Array Observation) (rel : Observation → Observation → Bool) : Nat :=
  a.foldl (fun n o ↦ n + (b.filter (rel o)).size) 0

/-- A sufficient support-cover certificate, applied separately with flagged,
pooled and announced-flag outcome equivalences. -/
private def smallEffectCover (obs : Array Observation)
    (rel : Observation → Observation → Bool) (bound : Nat) : Bool :=
  let small := obs.filter fun o ↦ (obs.filter (rel o)).size ≤ bound
  obs.all fun o ↦ small.any (·.row == o.row)

private def checkCrop (fill : Bool) (sites : Array Cyc)
    (ps : Array (Cyc × Std.HashSet Cyc)) : IO Unit := do
  let obs := observe sites ps
  let n := if fill then 47 else 45
  let ports := if fill then 887 else 873
  let flagged (a b : Observation) := a.route == b.route && a.lost == b.lost
  let pooled (a b : Observation) := a.lost == b.lost
  let reflected (o : Observation) := if o.route then o.lost.reverse else o.lost
  let commonPorts := sites.filter fun x ↦ !erased false x && !erased true x
  check (ps.size == n && sites.size == ports && obs.size == 2*n) "crop or hardware count"
  check (obs.all fun o ↦ o.lost.size == 17 && o.kept.size == ports - 17) "route widths"
  check (unique (obs.map (·.kept))) "packed words fail joint injectivity"
  check (unique (obs.map fun o ↦ (o.kept, o.mark))) "coherent marked words collide"
  check (common obs triple) "qutrit has unequal lost words"
  check (smallEffectCover obs flagged 3 && smallEffectCover obs pooled 3)
    "a row fails the rank-three support cover"
  check (unique (obs.map fun o ↦ (o.lost, o.mark)) &&
    unique (obs.map fun o ↦ (reflected o, o.mark))) "an announced phase outcome collides"
  check (obs.all fun o ↦ (obs.filter fun q ↦ o.mark == q.mark).all (·.row == o.row))
    "the phase string alone fails to identify the row"
  check (countHits (obs.filter (! ·.route)) (obs.filter (·.route))
      (fun a b ↦ a.mark == b.mark) == 4) "cross-route phase coincidences"

  let six := triple ++ triple.map (origin - ·)
  let seeds := obs.filter (fun o ↦ triple[0]? == some o.row)
  let cohort := obs.filter fun o ↦ six.contains o.row
  check (unique six && cohort.size == 12 && seeds.size == 2 &&
    six.all (fun x ↦
      (seeds.map reflected).all fun e ↦
        (cohort.filter fun o ↦ o.row == x && reflected o == e).size == 1))
    "reflection-aligned six-row code has unequal pooled records"
  check (smallEffectCover obs (fun a b ↦ reflected a == reflected b) 6)
    "reflection-aligned pool fails the rank-six support cover"
  check (obs.all fun o ↦ (obs.filter (flagged o)).size ≤ 4) "marginal rank exceeds four"
  let large := obs.filter fun o ↦ 3 ≤ (obs.filter (flagged o)).size
  let core := obs.filter fun o ↦ #[false, true].all fun s ↦
    large.any fun q ↦ q.row == o.row && q.route == s
  check (core.size == 24 && core.all fun o ↦ (core.filter (flagged o)).size ≤ 3)
    "rank-seven elimination fails for an arbitrary erased-port matching"
  check ((obs.filter fun o ↦ o.mark.any id).size == obs.size) "phase is absent on a route"
  let a := obs.filter (·.row == pair.1)
  let b := obs.filter (·.row == pair.2)
  check (a.size == 2 && b.size == 2 &&
    countHits a b flagged == 0 && countHits a b pooled == 1 &&
    countHits a b (fun o q ↦ reflected o == reflected q) == 0) "coherent qubit control"
  check (unique (ps.map fun (_, p) ↦ commonPorts.map p.contains))
    "common addressed survivors collide"
  IO.println s!"{n} rows, {sites.size} offsets, 17 erased per route, {obs.size} distinct packs"
  IO.println s!"{commonPorts.size} common addressed offsets, {n} distinct common words"
  IO.println "exact dimensions: 3 hidden, flagged or lex-pooled; 6 reflected pool; 1 announced"
  IO.println "any erased unitary: rank-seven elimination leaves 12 rows, then none"
  IO.println "qubit control: 0 flagged matches, 1 pooled match, out of 2 per row"

private def checkTransfer (ps qs : Array (Cyc × Std.HashSet Cyc))
    (sites : Array Cyc) : IO Unit := do
  let training := observe sites ps
  let held := observe sites qs
  let predictions := observe sites (restore ps)
  check (training.size == 90 && predictions.size == 90 && held.size == 94) "transfer corpus size"
  check (common training triple && common predictions triple && common held triple)
    "forecast qutrit has differing erased words"
  for marked in [false, true] do
    let key := fun o : Observation ↦ (o.kept, if marked then o.mark else #[])
    let literal := training.map key
    check (held.all fun o ↦ !literal.contains (key o)) "literal table predicts a held pack"
    let dictionary := training ++ predictions
    check (unique (dictionary.map key)) "contact-aware dictionary collisions"
    let hits := held.filter fun h ↦ dictionary.any fun o ↦ key h == key o
    let unknown := held.filter fun h ↦ !(dictionary.any fun o ↦ key h == key o)
    check (hits.size == 90 && unknown.size == 4 &&
      unknown.all (fun o ↦ contacts.contains o.row)) "coverage of held-out crop"
    check (hits.all fun h ↦ predictions.any fun p ↦
      key h == key p && h.row == p.row && h.route == p.route && h.lost == p.lost)
      "wrong held-out row, route or lost word"
    IO.println s!"held out (coherent marks {marked}): 0 literal hits; forecast 90 right, 4 unknown"

end HiddenLocationCheck

open TDCSG.Physics.HiddenLocation.Crop HiddenLocationCheck

def main : IO Unit := do
  let ps := patterns false
  let qs := patterns true
  let sites := hardware ps
  checkCrop false sites ps
  checkCrop true (hardware qs) qs
  checkTransfer ps qs sites

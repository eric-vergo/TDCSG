/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.LiftCost

open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Physics.SharedClock
open TDCSG.Physics.SharedClock.LiftCost

#print axioms relative_iff
#print axioms certificate
#print axioms LiftCost.optimal
#print axioms relative_optimal
#print axioms relative_multiplicity
#print axioms blocks_spectrum
#print axioms turns_spectrum
#print axioms LiftCost.bays
#print axioms farthest
#print axioms swap_turns
#print axioms LiftCost.seven
#print axioms census
#print axioms coloring_iff
#print axioms full_iff
#print axioms single_word_iff
#print axioms all_optimal_iff
#print axioms crossing_iff
#print axioms side_iff
#print axioms overlap
#print axioms crossing_optimal

-- The two parked inputs can both be negative over the identity.
example : ∃ w : Word, w.length = 12 ∧ ∀ (i : Fin 6) (v : SpinFiber),
    (eval 4 2 2 w).2 (position i, v) =
      (position i, if i ∈ ({4, 5} : Finset (Fin 6)) then -v else v) :=
  LiftCost.bays.1.1

-- An odd mask cannot be obtained by any choice of full turns.
example (w : Word) : ¬ ∃ u, Edited u w ∧ RelativeSpin u w {4} := by
  rintro ⟨u, _, h⟩
  simpa [Nat.even_iff] using h.even

-- A row with two transverse tests. Code zero passes only the second test.
example : accepts 2 false 0 = false ∧ accepts 2 true 0 = true := by decide +kernel

example : Optimal 7 (Target 3 5 1 0) := by
  rw [blocks_iff _ _ _ (by decide)]
  decide +kernel

example : Optimal 8 (Target 3 5 1 1) := by
  rw [blocks_iff _ _ _ (by decide)]
  decide +kernel

example : ∀ m, Optimal 7 (Target 1 5 0 m) :=
  (all_optimal_iff 1 5 0 (by decide)).mpr (by decide +kernel)

-- Independent breadth-first replay using all twelve signed images, with
-- no coordinate compression, positional table or distance queries in the search.
namespace CheckLift

abbrev Action := List SpinLabel

def domain : Action := (List.finRange 6).flatMap fun i ↦ [(i, false), (i, true)]

def alphabet (t : Bool) : Word :=
  if t then [(false, 1), (false, -1), (true, 1), (true, -1)]
  else (List.range 8).map (fun k ↦ (false, (k : ℤ))) ++
    (List.range 4).map (fun k ↦ (true, (k : ℤ)))

def key (s : SpinLabel) : ℕ := 2 * s.1.val + s.2.toNat

def search (t : Bool) : Std.HashMap Action ℕ := Id.run do
  let generators := (alphabet t).map fun b ↦ (domain.map (spinRun [b])).toArray
  let mut seen : Std.HashMap Action ℕ := ∅
  let mut front := [domain]
  seen := seen.insert domain 0
  for d in List.range 15 do
    let mut next := []
    for state in front do
      for g in generators do
        let new := state.map fun i ↦ g[key i]!
        if !seen.contains new then
          next := new :: next
          seen := seen.insert new (d + 1)
    front := next
  return seen

def replay (t : Bool) : IO Unit := do
  let seen := search t
  let rows := seen.toList.map fun (s, n) ↦
    let sign := pack fun i ↦ (s[2 * i.val]!).2
    (((s[0]!).1, (s[2]!).1, (s[4]!).1, sign), n)
  unless seen.size = 3840 ∧ (rows.map Prod.fst).eraseDups.length = 3840 do
    throw <| IO.userError "Unexpected number of lifted actions"
  for ((x, y, z, m), n) in rows do
    unless distance t x y z m = n do
      throw <| IO.userError s!"Wrong distance at {(x, y, z, m)}"
  IO.println (t, spectrum t)
  IO.println ("Shared swap", (List.range 15).map (multiplicity t 1 0 3))

#eval replay false
#eval replay true

end CheckLift

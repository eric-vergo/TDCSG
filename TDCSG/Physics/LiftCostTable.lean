/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftCostData

/-!
# A shortest-path certificate for both metrics

At each signed state check the distance change in every allowed direction,
and find one lowering direction unless the state is the identity.
-/

@[expose] public section

open TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

/-- Signed generator powers, reduced at the spin orders. Use negative one
for the inverse single steps. -/
def block : Fin 12 → Block :=
  ![(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5),
    (false, 6), (false, -1), (true, 0), (true, 1), (true, 2), (true, -1)]

/-- Indices usable at cost one in the individual-turn metric. -/
def single (j : Fin 12) : Bool := j == 1 || j == 7 || j == 9 || j == 11

def forward (j : Fin 12) (x : Site) := step (reduce (block j)) x

/-- Sign change on the first five input sites, pulled back through the current permutation. -/
def increment (x y z : Site) (j : Fin 12) : Code :=
  pack fun i ↦ sign [block j] (complete x y z i)

def neighbor (t : Bool) (x y z : Site) (m : Code) (j : Fin 12) : ℕ :=
  distance t (forward j x) (forward j y) (forward j z) (shift m (increment x y z j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Check all 3840 states in both metrics, including every signed block residue.
theorem certificate (t : Bool) (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (m : Code) :
    distance t x y z m ≤ (if t then 14 else 12) ∧
    (∀ j, (t = false ∨ single j = true) → neighbor t x y z m j ≤ distance t x y z m + 1) ∧
    ((x = 0 ∧ y = 1 ∧ z = 2 ∧ m = 0) ∨
      ∃ j, (t = false ∨ single j = true) ∧ neighbor t x y z m j + 1 = distance t x y z m) := by
  revert t x y z h m
  decide +kernel

end TDCSG.Physics.SharedClock.LiftCost

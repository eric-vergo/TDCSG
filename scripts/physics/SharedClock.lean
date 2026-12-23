/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.SharedClock

open Real TDCSG.Physics.SpinMask TDCSG.Physics.SensorBlocks
open TDCSG.Physics.ThickClock TDCSG.Physics.SharedClock

#print axioms TDCSG.Physics.SharedClock.necessary
#print axioms TDCSG.Physics.SharedClock.translation
#print axioms shared_iff
#print axioms card_range
#print axioms run_complete
#print axioms attain
#print axioms cost_le
#print axioms eval_position
#print axioms signed_step
#print axioms position_injective
#print axioms moves_iff_run
#print axioms single_costs
#print axioms ten_spec
#print axioms shared_cost
#print axioms opposite_shifts
#print axioms multiple_cost
#print axioms square_iff

example :
    (∃ w : Word, w.length = 10 ∧ Moves (Circle.exp (-(π / 4))) 2 (2 : ZMod 4) 3 3 2 w ∧
      Moves (Circle.exp (3 * π / 4)) 2 (2 : ZMod 4) 3 3 2 w) ∧
    ∀ w : Word, Moves (Circle.exp (-(π / 4))) 2 (2 : ZMod 4) 3 3 2 w ∧
      Moves (Circle.exp (3 * π / 4)) 2 (2 : ZMod 4) 3 3 2 w → 10 ≤ w.length :=
  shared_cost

-- The ten-block word also exchanges the two bays.
example : (eval 4 2 2 ten).1 (bay reference (0 : ZMod 4)) = bay reference (1 : ZMod 4) := by
  change (eval 4 2 2 ten).1 (position 4) = position 5
  rw [eval_position, show run ten 4 = 5 by decide +kernel]

-- Check negative and redundant powers all the way through to physical endpoints.
example : Moves reference 2 (2 : ZMod 4) 3 3 2
    [(true, -1), (false, -3), (true, 3), (false, -1), (true, -1), (false, 5),
      (true, 1), (false, 3), (true, 1), (false, 1), (true, 0), (false, 4)] := by
  rw [moves_iff_run]
  decide +kernel

-- A cost-nine reflection fixing 0 and 2, and a cost-ten reflection fixing no main tick.
private theorem clear_opposite (e : ZMod 4) (he : e = 1 ∨ e = 3) : Clear {0, 2} e := by
  simp only [Clear, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases he with rfl | rfl <;> decide +kernel

example : Optimal 9 (Shared (p := 4) reference 2 {0, 2} 0 1 0 3) :=
  multiple_cost (a := 0) (b := 1) (c := 0) (d := 3) (by decide) (by decide) (by decide)
    (clear_opposite _ (by decide)) (clear_opposite _ (by decide))
    ⟨0, by simp, 2, by simp, by decide⟩

example : Optimal 10 (Shared (p := 4) reference 2 {1, 3} 2 3 3 2) := by
  apply multiple_cost (a := 2) (b := 3) (c := 3) (d := 2) (by decide) (by decide) (by decide)
  · simp only [Clear, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
  · simp only [Clear, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
  exact ⟨1, by simp, 3, by simp, by decide⟩

-- Adjacent shifts collide on inputs even without a length limit.
example : ¬ ∃ w, Shared (p := 4) reference 2 {0, 1} 2 3 3 2 w := by
  rintro ⟨w, hw⟩
  exact (necessary (by decide) hw).1 0 (by simp) (by simp [show (3 : ZMod 4) - 2 = 1 by decide])

-- Opposite shifts fail as well if the output difference is two.
example : ¬ ∃ w, Shared (p := 4) reference 2 {0, 2} 0 1 0 2 w := by
  rintro ⟨w, hw⟩
  exact (necessary (by decide) hw).2 0 (by simp) (by simp)

-- Empty shift set and a full shift set with unchanged directed separation.
example : ∃ w : Word, w.length ≤ 10 ∧ Shared (p := 4) reference 2 ∅ 0 1 0 2 w :=
  (square_iff (by decide) (by decide) (by decide)).mpr (by simp [Clear])

example : Shared (p := 4) reference 2 Set.univ (0 : ZMod 4) 1 3 0 [(false, 1)] :=
  translation (by norm_num) (by decide : (0 : ZMod 4) - 3 = 1 - 0) _ _

-- A composite level with a collision on the output side only.
example (u : Circle) (R : ℝ) : ¬ ∃ w, Shared u R {0, 3} (0 : ZMod 6) 1 0 3 w := by
  rintro ⟨w, hw⟩
  exact (necessary (by decide) hw).2 0 (by simp) (by simp)

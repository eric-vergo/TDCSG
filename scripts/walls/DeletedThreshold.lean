/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/

import TDCSG.Walls

/-!
# Checks for the exact cutoff-eight duration after one loss
-/

open TDCSG.Walls.DeletedPulse
open TDCSG.Walls.EdgeCrossover (pulse)
open TDCSG.Walls.PulseDuration (errors)

example : List.ofFn (fun t : Fin 5 ↦ eightDuration t) = [21, 28, 35, 38, 45] := by decide

example : Identifies 8 4 45 := eight_threshold_iff.mpr (by decide)

example : ¬ Identifies 8 4 44 := fun h ↦ (by decide : ¬ eightDuration 4 ≤ 44)
  (eight_threshold_iff.mp h)

example : Identifies 8 100 813 := eight_threshold_iff.mpr (by decide)

example : ¬ Identifies 8 100 812 := fun h ↦ (by decide : ¬ eightDuration 100 ≤ 812)
  (eight_threshold_iff.mp h)

example : errors 44 (dropTick 4 (pulse 4 1 0)) (dropTick 7 (pulse 8 2 1)) = 9 :=
  four_eight_at_threshold 4

example : errors 43 (dropTick 4 (pulse 4 1 0)) (dropTick 7 (pulse 8 2 1)) = 8 :=
  four_eight 4

example : TDCSG.Walls.IndexedPulse.changes 44 (dropTick 4 (pulse 4 1 0))
    (dropTick 7 (pulse 8 2 1)) = {11, 14, 19, 22, 27, 30, 35, 38, 43} := by
  rw [four_eight_survivor_changes]
  decide +kernel

#print axioms eight_distance_lower
#print axioms eight_threshold_iff
#print axioms four_eight_disk_disagrees
#print axioms four_eight_at_threshold

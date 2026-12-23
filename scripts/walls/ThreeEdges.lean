/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/

import TDCSG.Walls

/-!
# Sharp nominal lengths after one unlocated deletion
-/

open TDCSG.Walls.DeletedPulse
open TDCSG.Walls.EdgeCrossover (candidates pulse)
open TDCSG.Walls.PulseDuration (errors)

example : Identifies 9 0 23 := (clean_all_iff (by decide)).mpr (by decide)

example : ¬ Identifies 9 0 22 := fun h ↦ (by decide : ¬ 3 * 9 - 9 / 3 - 1 ≤ 22)
  ((clean_all_iff (by decide)).mp h)

example : Identifies 61 0 162 := (clean_all_iff (by decide)).mpr (by decide)

example : Identifies 9 4 48 := (nine_small_iff (by decide)).mpr (by decide)

example : Identifies 10 6 62 := (ten_small_iff (by decide)).mpr (by decide)

example : errors 46 (dropTick 0 (pulse 8 2 1)) (dropTick 22 (pulse 9 3 5)) = 8 := by
  decide +kernel

example : errors 60 (dropTick 0 (pulse 9 3 2)) (dropTick 27 (pulse 10 3 6)) = 12 := by
  decide +kernel

private def pairTest (n m t L : ℕ) : Bool :=
  (candidates n).all fun (n', u, a) ↦ n' != n ||
    (candidates m).all fun (m', v, b) ↦ m' != m ||
      decide (2 * t < scan (2 * t) (pulse n u a) (pulse m v b) (L - 1) 0 0 0 0)

set_option maxHeartbeats 5000000 in
-- Check the canonical four/eight phase pairs at the four smallest budgets.
example : (List.range 4).all (fun t ↦ pairTest 4 8 t (8 * t + 13)) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Check the two top orders at the first crossover for cutoff nine.
example : pairTest 8 9 5 51 = true := by decide +kernel

example : errors 49 (dropTick 47 (pulse 8 2 1)) (dropTick 23 (pulse 9 3 4)) ≤ 10 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
-- Check the two top orders at the first crossover for cutoff ten.
example : pairTest 9 10 7 65 = true := by decide +kernel

example : errors 63 (dropTick 60 (pulse 9 3 3)) (dropTick 27 (pulse 10 3 6)) ≤ 14 := by
  decide +kernel

example : Identifies 9 5 53 := (nine_tail_iff (by decide)).mpr (by decide)

example : Identifies 10 7 69 := (ten_tail_iff (by decide)).mpr (by decide)

example : ¬ Identifies 10 7 68 := fun h ↦ (by decide : ¬ 8 * 7 + 13 ≤ 68)
  ((ten_tail_iff (by decide)).mp h)

example : Identifies 10 100 813 := (ten_tail_iff (by decide)).mpr (by decide)

#print axioms clean_all_iff
#print axioms ThreeEdges.triple_or_two_runs
#print axioms ThreeEdges.two_runs_ne
#print axioms nine_small_iff
#print axioms ten_small_iff
#print axioms order_nine_distance_lower
#print axioms order_ten_distance_lower
#print axioms nine_tail_iff
#print axioms ten_tail_iff

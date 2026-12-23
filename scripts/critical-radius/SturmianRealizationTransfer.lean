/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing.DeletedResonance
import TDCSG.Walls.DeletedPulseSharp
import TDCSG.CriticalRadius.SturmianRealizationCost

/-!
# Comparing clocks and comparing fields

Run `lake env lean scripts/critical-radius/SturmianRealizationTransfer.lean`.
-/

open TDCSG TDCSG.Smoothing TDCSG.Smoothing.DeletedResonance
open TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian

namespace SturmianRealizationTransfer

example : lost 12 0 := (lost_iff (by decide)).mpr (by decide)
example : ¬lost 13 0 := by rw [lost_iff (by decide)]; decide
example : lost 812 100 := (lost_iff (by decide)).mpr (by decide)
example : ¬lost 813 100 := by rw [lost_iff (by decide)]; decide

-- One reading is missing, so the same number of observed bits costs one extra tick.
theorem equal_observations {L t : ℕ} :
    lost (L + 1) t ∧ ¬SlowResonance.ambiguous (9 / 25) 0 L t ↔
      8 * t + 7 ≤ L ∧ L < 8 * t + 12 := by
  rw [lost_iff (by omega), SlowResonance.ambiguity_iff]
  omega

-- At three substitutions the two deleted experiments differ at just one nominal length.
theorem single_tick {L : ℕ} (hL : 0 < L) :
    ¬lost L 3 ∧ ¬Walls.DeletedPulse.Identifies 8 3 L ↔ L = 37 := by
  rw [lost_iff hL, Walls.DeletedPulse.eight_iff (by decide)]
  norm_num [Walls.DeletedPulse.eight]
  omega

-- Equal arithmetic dimension does not determine which slopes are realizable.
theorem same_degree :
    Module.finrank ℚ (cyclotomicField 5) = Module.finrank ℚ (cyclotomicField 12) ∧
      (∃ r w z, Tracks 5 r w (Physics.Fibonacci.record 0) z) ∧
      ¬ ∃ r w z, Tracks 12 r w (Physics.Fibonacci.record 0) z := by
  rw [finrank_cyclotomicField_of_ne_zero (by decide), finrank_cyclotomicField_of_ne_zero
    (n := 12) (by decide), tracks_record_iff (by decide) ⟨le_rfl, zero_lt_one⟩,
    tracks_record_iff (n := 12) (by decide) ⟨le_rfl, zero_lt_one⟩]
  decide

#print axioms pulse_bound
#print axioms lost_iff
#print axioms equal_observations
#print axioms single_tick
#print axioms same_degree

end SturmianRealizationTransfer

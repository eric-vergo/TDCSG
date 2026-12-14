/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing.RandomTwistProfiles
import TDCSG.Smoothing.RandomTwistWords

/-! # Finite-word and axiom checks for random twists -/

open TDCSG.Smoothing.RandomTwist

/-- One surviving word out of four equally weighted words. The second
letter can reach the target after the first letter leaves the state fixed. -/
example : hitProbability (1 / 2) id Nat.succ {n | 1 ≤ n} 2 0 = 3 / 4 := by
  norm_num [hitProbability, mean_succ, average, absorb]

/-- The empty word counts as a hit from a point already in the target. -/
example : hitProbability (1 / 3) id Nat.succ ({2} : Set ℕ) 0 2 = 1 := by
  exact hitProbability_of_mem _ _ (by simp)

#print axioms le_drift_posPart
#print axioms Stationary.integral_drift_eq_zero
#print axioms CutoffTests.ae_weight_eq_zero
#print axioms CutoffTests.eq_zero_of_logistic_sq_radius
#print axioms mul_hitProbability_le
#print axioms mul_survivalProbability_le
#print axioms mul_survivalProbability_le_of_block_drift
#print axioms tendsto_hitProbability_one
#print axioms hasDerivAt_logisticPotential
#print axioms tendsto_exp_mul_logisticVelocity
#print axioms integral_Ioi_logisticVelocity

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Dense-ball clearance checks through the public library -/

open Real Set TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

namespace ClearanceLowerChecks

private theorem half_angle_pos : 0 < sin (π / 8) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- The endpoints can lie strictly inside a unit disk whose center is nonzero. -/
theorem qubit_in_open_ball :
    FitsWith (Metric.ball (1 : ℂ) 1) 4 2 (sin (π / 8) / 2) := by
  have hd : Metric.closedBall (1 : ℂ) 1 ⊆ closure (Metric.ball 1 1) := by
    rw [closure_ball _ one_ne_zero]
  apply of_dense (k := 2) hd one_pos (half_pos half_angle_pos) le_rfl
  norm_num [half_lt_self half_angle_pos]

/-- The angular endpoint is excluded for every width even with the full open disk. -/
theorem qubit_boundary_excluded :
    ¬ ∃ m, FitsWith (Metric.ball (1 : ℂ) 1) m 2 (sin (π / 8)) := by
  have hd : Metric.closedBall (1 : ℂ) 1 ⊆ closure (Metric.ball 1 1) := by
    rw [closure_ball _ one_ne_zero]
  rw [exists_fitsWith_iff hd Metric.ball_subset_closedBall one_pos half_angle_pos le_rfl]
  norm_num

/-- The code at this clearance needs at least four bits. -/
theorem qubit_width_three_excluded :
    ¬ FitsWith (Metric.ball (1 : ℂ) 1) 3 2 (sin (π / 8) / 2) := by
  intro h
  have := (h.fits (half_pos half_angle_pos)).width le_rfl
  omega

end ClearanceLowerChecks

#print axioms of_dense
#print axioms exists_fitsWith_iff
#print axioms ClearanceLowerChecks.qubit_in_open_ball
#print axioms ClearanceLowerChecks.qubit_boundary_excluded
#print axioms ClearanceLowerChecks.qubit_width_three_excluded

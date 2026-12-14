/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

import TDCSG.Smoothing.SignedCapThreshold
import TDCSG.Smoothing.SignedCapBounds
import TDCSG.Smoothing.SignedCapReadout

/-! # Downstream checks for signed support -/

set_option linter.privateModule false

open TDCSG.Smoothing.SignedCap Real

example : 1 < fold 2 ∧ fold 2 = 2 - log 2 :=
  ⟨fold_min (by norm_num) (by norm_num), rfl⟩

example : 0 < deriv (axisGap 4 1 (1 / 2)) (1 / 2) := by
  apply support_slope (by norm_num) ⟨by norm_num, by norm_num⟩
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold radSq
  rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv]
  linarith

example : ∃ X, IsGreatest {x | ∃ y, level 4 0 1 2 x y} X ∧ ∃ y ≠ 0, level 4 0 1 2 X y := by
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  have he : coord 4 0 1 (1 / 2) (1 / 2) = 4 - log 2 / 2 := by
    unfold coord
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, one_div, log_inv]
    ring
  have hr : radSq 4 1 (1 / 2) = 16 - log 2 := by
    unfold radSq
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv]
    ring
  obtain ⟨X, hs, ht⟩ := threshold (R := 4) (d := 0) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)
  refine ⟨X, hs, ht.mpr ?_⟩
  unfold axisGap
  rw [he, hr]
  have hv : 4 - log 2 / 2 < √(16 - log 2) := by
    apply (lt_sqrt (by linarith)).mpr
    nlinarith
  linarith

#print axioms level_iff
#print axioms coord_tangent
#print axioms coord_lt
#print axioms forward_support
#print axioms margin
#print axioms axisGap_deriv
#print axioms support_slope
#print axioms axis_root
#print axioms threshold
#print axioms coord_loss
#print axioms fold_min
#print axioms fold_lt
#print axioms gain_max
#print axioms gain_lt
#print axioms quartic_max
#print axioms support_upper
#print axioms support_lower
#print axioms readout

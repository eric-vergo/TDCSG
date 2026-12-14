/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

import TDCSG.Smoothing.OuterEntryLogistic
import TDCSG.Smoothing.OuterEntryPulse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Downstream checks for first outer entry
-/

set_option linter.privateModule false

noncomputable section

open Real Set TDCSG TDCSG.Smoothing TDCSG.Smoothing.OuterEntry

private theorem exp_step {n : ℝ} (hn : 0 ≤ n) : 1 < exp (n + 1) - exp n := by
  have ha : 1 ≤ exp n := by simpa using exp_le_exp.mpr hn
  have hb : 1 < exp 1 - 1 := by linarith [exp_one_gt_two]
  rw [exp_add, ← mul_sub_one]
  exact hb.trans_le (le_mul_of_one_le_left (by linarith) ha)

example : 1 < value 4 (-2) 1 2 3 0 := by
  norm_num [value]
  simpa only [show (6 : ℝ) + 1 = 7 by norm_num] using exp_step (n := 6) (by norm_num)

example : ∃ x ∈ Icc (1 : ℝ) 2, hit 4 (-2) 1 2 x 0 ∧ ¬ outer 4 (-2) 1 2 3 x 0 := by
  let f := fun x ↦ value 4 (-2) 1 2 x 0
  have hf : Continuous f := by unfold f value; fun_prop
  have h₁ : 1 < f 1 := by
    norm_num [f, value]
    simpa only [show (14 : ℝ) + 1 = 15 by norm_num] using exp_step (n := 14) (by norm_num)
  have h₂ : f 2 = 0 := by norm_num [f, value]
  obtain ⟨x, ⟨hlo, hhi⟩, hval⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    hf.continuousOn (show (1 : ℝ) ∈ Icc (f 2) (f 1) from ⟨by rw [h₂]; norm_num, h₁.le⟩)
  change value 4 (-2) 1 2 x 0 = 1 at hval
  refine ⟨x, ⟨hlo, hhi⟩, ⟨by rw [hval]; norm_num, hval.le⟩, ?_⟩
  intro h
  have hh := h.1
  nlinarith only [hh, pow_le_pow_left₀ (show 0 ≤ x by linarith) hhi 2]

example : outer 4 (-2) 1 2 3 4 0 := by
  norm_num [outer, hit, value, exp_lt_one_iff]
  exact (exp_pos _).le

example : SignedCap.coord 4 0 1 (1 / 2) (4 / 5) <
    SignedCap.coord 4 0 1 (1 / 2) (3 / 5) := by
  apply clipped_coord (a := 3 / 5) (b := 9 / 10)
  all_goals norm_num [mem_Ioo, max_def, min_def]

private def logisticFiber (x y : ℝ) : Prop :=
  log (1 + exp (16 - (x ^ 2 + y ^ 2))) -
    log (1 + exp (2 * (9 - log 2 / 2 - ((x - 1) ^ 2 + y ^ 2)))) = log 2

example : ∃ X, IsGreatest {x | ∃ y, logisticFiber x y} X ∧
    ∃ y ≠ 0, logisticFiber X y := by
  have he (x y : ℝ) : logisticFiber x y ↔ SignedCap.level 4 0 1 2 x y := by
    have h := logistic_level_iff (R := 4) (d := -log 2 / 2) (α := 1)
      (β := 2) (ε := 1) (x := x) (y := y) (by norm_num) (by norm_num)
    have hd : -log 2 / 2 + log (1 + 1) / 2 = 0 := by norm_num; ring
    rw [hd] at h
    norm_num [logisticFiber] at h ⊢
    simpa only [sub_eq_add_neg, neg_div] using h
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hr : SignedCap.radSq 4 1 (1 / 2) = 16 - log 2 := by
    unfold SignedCap.radSq
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv]
    ring
  have hx : SignedCap.coord 4 0 1 (1 / 2) (1 / 2) = 4 - log 2 / 2 := by
    unfold SignedCap.coord
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, one_div, log_inv]
    ring
  obtain ⟨X, hs, ht⟩ := SignedCap.threshold (R := 4) (d := 0)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)
  have hstrict : SignedCap.axisGap 4 1 (1 / 2) (1 / 2) < 0 := by
    unfold SignedCap.axisGap
    rw [hx, hr]
    have hv : 4 - log 2 / 2 < √(16 - log 2) := by
      apply (lt_sqrt (by linarith)).mpr
      nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith
  simp only [he]
  exact ⟨X, hs, ht.mpr hstrict⟩

example : Walls.PulseDuration.duration 7 1 = 18 := by decide

#print axioms axis_le
#print axioms guard_separates
#print axioms ray_level
#print axioms ratio_le
#print axioms passage_bracket
#print axioms clipped_coord
#print axioms log_sub_le_iff
#print axioms logistic_level_iff
#print axioms diskFlag_eq
#print axioms pulse_replay
#print axioms pulse_unique

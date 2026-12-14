/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

import TDCSG.Smoothing.EdgeRecovery
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! # Downstream tests of the unordered radial envelope decoder -/

set_option linter.privateModule false

open TDCSG.Smoothing.EdgeRecovery

private noncomputable def axes : Frame (Fin 4) where
  weight := fun _ ↦ 1 / 4
  x := ![1, 0, -1, 0]
  y := ![0, 1, 0, -1]
  weight_nonneg := by intro i; norm_num
  abs_x_le := by intro i; fin_cases i <;> norm_num
  abs_y_le := by intro i; fin_cases i <;> norm_num
  mass := by norm_num [mean, Fin.sum_univ_four]
  mean_x := by norm_num [mean, Fin.sum_univ_four]
  mean_y := by norm_num [mean, Fin.sum_univ_four]
  mean_xx := by norm_num [mean, Fin.sum_univ_four]
  mean_xy := by norm_num [mean, Fin.sum_univ_four]
  mean_yy := by norm_num [mean, Fin.sum_univ_four]

example : axes.fit (fun _ ↦ ![21, 19, 17, 19]) (0, 0) 1 = (1, 0) := by
  apply (axes.exact_recovery _ _ _ 19 ?_).1
  funext i
  fin_cases i <;> norm_num [Frame.fit, Frame.affine, axes]

example : ∃ readout : Fin 4 → ℝ,
    (∀ i, |readout i - ![2, 1, 0, 1] i| ≤ 2) ∧
    (∀ i, |readout i + ![2, 1, 0, 1] i| ≤ 2) := by
  have hscale (i : Fin 4) : (2 : ℝ) * ![1, 1 / 2, 0, 1 / 2] i = ![2, 1, 0, 1] i := by
    fin_cases i <;> norm_num
  obtain ⟨m, hp, hn⟩ := opposite_sign_overlap (a := 2) (η := 2)
    (b := ![1, 1 / 2, 0, 1 / 2]) (by norm_num) le_rfl
    (by intro i; fin_cases i <;> norm_num)
  exact ⟨m, fun i ↦ hscale i ▸ hp i, fun i ↦ hscale i ▸ hn i⟩

#print axioms Frame.exact_recovery
#print axioms Frame.baseline_error
#print axioms Frame.fit_error
#print axioms peak_estimate
#print axioms opposite_sign_overlap
#print axioms direction_estimate
#print axioms amplitude_rescale

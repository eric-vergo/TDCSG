/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.MixedHeight
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Angular slack at the polygon radius

In the chart of order at least twenty, aim for sixty degrees minus half
the other turn angle. Both switches have uniform slack proportional to
the input distance from the centre.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.PolygonHeight

variable {m n : ℕ} {β δ : ℝ} {z e : ℂ}

theorem angle_bounds (hm : 3 ≤ m) (hm' : m ≤ 6) :
    π / 6 ≤ π / m ∧ π / m ≤ π / 3 := by
  constructor
  · gcongr
    exact_mod_cast hm'
  · gcongr
    exact_mod_cast hm

theorem two_le_side (hm : 3 ≤ m) (hm' : m ≤ 6) :
    2 ≤ 4 * Real.sin (π / m) := by
  obtain ⟨hl, hh⟩ := angle_bounds hm hm'
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) hl
  rw [Real.sin_pi_div_six] at h
  linarith

private theorem trig (hl : π / 6 ≤ β) (hh : β ≤ π / 3)
    (hδ : |δ - (π / 3 - β)| ≤ 3 * (π / 20)) :
    0.52 ≤ Real.cos δ ∧ 0.52 ≤ Real.sin (δ + β) ∧ 0.04 ≤ Real.cos (δ + β) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hδ
  have hs : 0.52 ≤ Real.sin 0.57 := by
    linarith [Real.sin_ge_sub_cube (show (0 : ℝ) ≤ 0.57 by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
    have h : |δ| ≤ 19 * π / 60 := by
      rw [abs_le]
      constructor <;> linarith [Real.pi_pos]
    exact hs.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [abs_nonneg δ]) (by linarith [Real.pi_gt_d2]))
  · exact hs.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2]))
  · rw [← Real.sin_pi_div_two_sub]
    have h : 0.04 ≤ Real.sin 0.05 := by
      linarith [Real.sin_ge_sub_cube (show (0 : ℝ) ≤ 0.05 by norm_num)]
    exact h.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2]))

/-- Both squared norms lose at least `0.08 * ‖z‖` relative to the squared
side length, and the final coordinate stays away from zero. -/
theorem pair_bounds (hm : 3 ≤ m) (hm' : m ≤ 6) (hn : 20 ≤ n)
    (hz : ‖z‖ ≤ 4 * Real.sin (π / m)) (he : ‖e‖ = 1)
    (h : e * conj z = (‖z‖ : ℂ) * exp (δ * I))
    (hδ : |δ - (π / 3 - π / m)| ≤ 3 * (π / n)) :
    let R := 4 * Real.sin (π / m)
    let y := 2 * (e * exp (((2 * (π / m) : ℝ) : ℂ) * I)) - (2 * e - z)
    ‖2 * e - z‖ ^ 2 ≤ R ^ 2 - 0.08 * ‖z‖ ∧
      ‖y‖ ^ 2 ≤ R ^ 2 - 0.08 * ‖z‖ ∧ 0.05 ≤ ‖y‖ := by
  intro R y
  have hb : π / n ≤ π / 20 := by gcongr; exact_mod_cast hn
  obtain ⟨hl, hh⟩ := angle_bounds hm hm'
  obtain ⟨h₁, h₂, h₃⟩ := trig hl hh (hδ.trans (by linarith))
  have hR : 2 ≤ R := two_le_side hm hm'
  have hR₀ : 0 ≤ R := by linarith
  have hd : ‖z‖ ≤ R := hz
  have hsq := Height.step_sq (n := m) he h 0
  simp only [zpow_zero, mul_one, Int.cast_zero, zero_mul, sub_zero] at hsq
  have hs : ‖y‖ ^ 2 = ‖z‖ ^ 2 + R ^ 2 - 2 * ‖z‖ * R * Real.sin (δ + π / m) := by
    unfold y R
    rw [Height.Mixed.second_sq he h]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq]
    linarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg z),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ R + ‖z‖ - 2 by linarith [norm_nonneg z])]
  · rw [hs]
    have hgap : R + 0.08 ≤ 2 * R * Real.sin (δ + π / m) := by
      linarith [mul_le_mul_of_nonneg_left h₂ hR₀]
    linarith [mul_le_mul_of_nonneg_left hgap (norm_nonneg z),
      mul_le_mul_of_nonneg_left hd (norm_nonneg z)]
  · have heq : ‖y‖ ^ 2 = (‖z‖ - R * Real.sin (δ + π / m)) ^ 2 +
        (R * Real.cos (δ + π / m)) ^ 2 := by
      rw [hs]
      linear_combination -R ^ 2 * Real.sin_sq_add_cos_sq (δ + π / m)
    have hc : 0.05 ≤ R * Real.cos (δ + π / m) := by
      linarith [mul_le_mul hR h₃ (by norm_num) hR₀]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [heq]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (by norm_num) hc 2)

end TDCSG.Supercritical.PolygonHeight

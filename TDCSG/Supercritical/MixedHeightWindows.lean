/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.MixedHeightBasic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A common window for both switches

Let the first direction make an angle `δ` between two and fifty-eight
degrees with the chart coordinate. Turn that direction counterclockwise
by `2β` for the second switch. The two norms stay in the annulus for
every such `δ`, simultaneously for all `π / 14 ≤ β ≤ π / 7`.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Height.Mixed

variable {δ β d : ℝ} {e z : ℂ}

private theorem sin_bounds (hl : π / 14 ≤ β) (hh : β ≤ π / 7) :
    0.2 ≤ Real.sin β ∧ Real.sin β ≤ 0.45 := by
  have h₁ : 0 ≤ β := by linarith [Real.pi_pos]
  have h₂ : β ≤ 0.45 := by linarith [Real.pi_lt_d2]
  exact ⟨by linarith [Real.sin_ge_sub_cube h₁, pow_le_pow_left₀ h₁ h₂ 3, Real.pi_gt_d2],
    (Real.sin_le h₁).trans h₂⟩

private theorem cos_bound (hl : π / 14 ≤ β) (hh : β ≤ π / 7)
    (h₁ : π / 90 ≤ δ) (h₂ : δ ≤ 29 * π / 90) :
    0.09 ≤ Real.cos (δ + β) := by
  rw [← Real.sin_pi_div_two_sub]
  have hs : 0.09 ≤ Real.sin 0.1 := by
    linarith [Real.sin_ge_sub_cube (show (0 : ℝ) ≤ 0.1 by norm_num)]
  exact hs.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2]))

private theorem sin_gap (hl : π / 14 ≤ β) (hh : β ≤ π / 7)
    (h₁ : π / 90 ≤ δ) (h₂ : δ ≤ 29 * π / 90) :
    0.01 ≤ Real.sin (δ + β) - Real.sin β := by
  rw [Real.sin_sub_sin]
  have hs : 0.01 ≤ Real.sin ((δ + β - β) / 2) := by
    apply le_trans _ (Real.sin_le_sin_of_le_of_le_pi_div_two (x := 0.015)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2]))
    linarith [Real.sin_ge_sub_cube (show (0 : ℝ) ≤ 0.015 by norm_num)]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (x := (δ + β + β) / 2) (y := π / 3)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hc
  linarith [mul_le_mul hs hc (by norm_num) (by linarith)]

private theorem second_bounds (hd : 0.05 ≤ d) (hd' : d ≤ 1.98)
    (hl : π / 14 ≤ β) (hh : β ≤ π / 7) (h₁ : π / 90 ≤ δ) (h₂ : δ ≤ 29 * π / 90) :
    0.05 ^ 2 ≤ d ^ 2 + 16 * Real.sin β ^ 2 - 8 * d * Real.sin β * Real.sin (δ + β) ∧
      d ^ 2 + 16 * Real.sin β ^ 2 - 8 * d * Real.sin β * Real.sin (δ + β) ≤ 1.98 ^ 2 := by
  obtain ⟨hs, hs'⟩ := sin_bounds hl hh
  have hs₀ : 0 ≤ Real.sin β := by linarith
  constructor
  · have hc := cos_bound hl hh h₁ h₂
    have hsc : 0.05 ≤ 4 * Real.sin β * Real.cos (δ + β) := by
      linarith [mul_le_mul hs hc (by norm_num) hs₀]
    have he : d ^ 2 + 16 * Real.sin β ^ 2 - 8 * d * Real.sin β * Real.sin (δ + β) =
        (d - 4 * Real.sin β * Real.sin (δ + β)) ^ 2 +
        (4 * Real.sin β * Real.cos (δ + β)) ^ 2 := by
      linear_combination -16 * Real.sin β ^ 2 * Real.sin_sq_add_cos_sq (δ + β)
    rw [he]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (by norm_num) hsc 2)
  · rcases le_total (8 * Real.sin β * Real.sin (δ + β)) (d + 1.98) with h | h
    · have hgap : 2 * Real.sin β ≤ 1.98 * Real.sin (δ + β) := by
        linarith [sin_gap hl hh h₁ h₂]
      linarith [mul_le_mul_of_nonneg_left hgap hs₀,
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd')]
    · linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d by linarith),
        pow_le_pow_left₀ hs₀ hs' 2]

/-- Squared norm after the two switches for a prescribed relative angle `2β`. -/
theorem second_sq (he : ‖e‖ = 1)
    (h : e * conj z = (‖z‖ : ℂ) * exp (δ * I)) (β : ℝ) :
    ‖2 * (e * exp (((2 * β : ℝ) : ℂ) * I)) - (2 * e - z)‖ ^ 2 =
      ‖z‖ ^ 2 + 16 * Real.sin β ^ 2 - 8 * ‖z‖ * Real.sin β * Real.sin (δ + β) := by
  let q := exp (((2 * β : ℝ) : ℂ) * I)
  have hq : ‖q‖ = 1 := norm_exp_ofReal_mul_I _
  have hd : normSq (q - 1) = 4 * Real.sin β ^ 2 := by
    rw [normSq_sub, normSq_eq_norm_sq, hq, normSq_one, map_one, mul_one,
      show q.re = Real.cos (2 * β) from exp_ofReal_mul_I_re _, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq β]
  have hcross : (2 * (q - 1) * e * conj z).re =
      -4 * ‖z‖ * Real.sin (δ + β) * Real.sin β := by
    rw [show 2 * (q - 1) * e * conj z = 2 * ((e * conj z) * q - e * conj z) by ring,
      h, mul_assoc (‖z‖ : ℂ), show exp (δ * I) * q =
        exp (((δ + 2 * β : ℝ) : ℂ) * I) by
          unfold q
          rw [← exp_add, ofReal_add, add_mul],
      ← mul_sub, two_mul, add_re, re_ofReal_mul, sub_re, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_re, Real.cos_sub_cos,
      show (δ + 2 * β + δ) / 2 = δ + β by ring,
      show (δ + 2 * β - δ) / 2 = β by ring]
    ring
  rw [show 2 * (e * q) - (2 * e - z) = 2 * (q - 1) * e + z by ring, Complex.sq_norm,
    normSq_add, normSq_mul, normSq_mul, normSq_ofNat, hd, normSq_eq_norm_sq, he,
    normSq_eq_norm_sq, hcross]
  ring

/-- The same second turn works for every allowed positive angular error. -/
theorem safe_pair (hz : Safe z) (he : ‖e‖ = 1)
    (h : e * conj z = (‖z‖ : ℂ) * exp (δ * I))
    (hl : π / 14 ≤ β) (hh : β ≤ π / 7) (h₁ : π / 90 ≤ δ) (h₂ : δ ≤ 29 * π / 90) :
    Safe (2 * e - z) ∧ Safe (2 * (e * exp (((2 * β : ℝ) : ℂ) * I)) - (2 * e - z)) := by
  have hsq := step_sq (n := 7) he h 0
  simp only [zpow_zero, mul_one, Int.cast_zero, zero_mul, sub_zero] at hsq
  have hδ : |δ| = δ := abs_of_nonneg (by linarith [Real.pi_pos])
  have ha := step_bounds hz.1 hz.2 (t := δ) (by rwa [hδ]) (by rwa [hδ])
  have hb := second_bounds hz.1 hz.2 hl hh h₁ h₂
  rw [← hsq] at ha
  rw [← second_sq he h] at hb
  exact ⟨⟨(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ha.1,
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ha.2⟩,
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hb.1,
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hb.2⟩

end TDCSG.Supercritical.Height.Mixed


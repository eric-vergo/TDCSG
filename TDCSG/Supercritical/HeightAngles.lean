/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusAngles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Legal angular windows for a chart switch

At radius `1.98`, displacements making an angle from two to fifty-eight
degrees with the chart coordinate preserve the annulus with inner radius
`0.05`. The nearest-power construction permits a prescribed angular bias.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Height

variable {n : ℕ}

/-- Choose a clockwise power with signed deviation at most half a step
from the desired angle `a`. -/
theorem nearest (hn : 7 ≤ n) (y : ℂ) (a : ℝ) :
    ∃ (j : ℕ) (δ : ℝ), |δ - a| ≤ π / n ∧
      Letter.factor n .a ^ j * conj y = (‖y‖ : ℂ) * exp (δ * I) := by
  let z := conj y * exp (-(a * I))
  have hz : ‖z‖ = ‖y‖ := by
    simp [z, norm_exp]
  have he (k : ℕ) (t : ℝ)
      (h : Letter.factor n .a ^ k * z = (‖z‖ : ℂ) * exp (t * I)) :
      Letter.factor n .a ^ k * conj y = (‖y‖ : ℂ) * exp (((t + a : ℝ) : ℂ) * I) := by
    rw [hz] at h
    rw [ofReal_add, add_mul, exp_add, ← mul_assoc, ← h, mul_assoc, show z * exp (a * I) = conj y by
      unfold z; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]]
  obtain ⟨j, t, ht, ht', h, h'⟩ := Annulus.bracket hn z
  by_cases hle : t ≤ π / n
  · exact ⟨j, t + a, abs_le.mpr ⟨by linarith, by linarith⟩, he j _ h⟩
  · exact ⟨j + 1, t - 2 * (π / n) + a, abs_le.mpr ⟨by linarith, by linarith⟩, he _ _ h'⟩

/-- Squared output norm for the step `p` positions clockwise of the chosen direction. -/
theorem step_sq {y u : ℂ} {δ : ℝ} (hu : ‖u‖ = 1)
    (h : u * conj y = (‖y‖ : ℂ) * exp (δ * I)) (p : ℤ) :
    ‖2 * (u * Letter.factor n .a ^ p) - y‖ ^ 2 =
      4 + ‖y‖ ^ 2 - 4 * ‖y‖ * Real.cos (δ - p * (2 * (π / n))) := by
  have hω : ‖Letter.factor n .a‖ = 1 := by rw [Letter.factor, norm_exp_rotationAngle]
  have he : u * Letter.factor n .a ^ p * conj y =
      (‖y‖ : ℂ) * exp (((δ - p * (2 * (π / n)) : ℝ) : ℂ) * I) := by
    rw [mul_right_comm, h, Letter.factor, ← exp_int_mul, mul_assoc, ← exp_add]
    push_cast
    ring_nf
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm, norm_mul, Complex.norm_two, norm_mul,
    hu, norm_zpow, hω, one_zpow,
    ← Complex.sq_norm, mul_assoc 2, he, two_mul (_ : ℂ), add_re,
    mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re]
  ring

private theorem sin_cut : 0.03 ≤ Real.sin (π / 90) := by
  have h₁ : 0 < π / 90 := by positivity
  have h₂ : π / 90 ≤ 0.04 := by linarith [Real.pi_lt_d2]
  have h₃ := pow_le_pow_left₀ h₁.le h₂ 3
  linarith [Real.sin_ge_sub_cube h₁.le, Real.pi_gt_three]

private theorem cos_cut : 0.51 ≤ Real.cos (29 * π / 90) := by
  have h₁ : 0 < π / 90 := by positivity
  have h₂ : π / 90 ≤ 0.04 := by linarith [Real.pi_lt_d2]
  rw [show 29 * π / 90 = π / 3 - π / 90 by ring, Real.cos_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  have hs : (1 : ℝ) ≤ Real.sqrt 3 := by norm_num [Real.le_sqrt]
  linarith [Real.one_sub_sq_div_two_le_cos (x := π / 90), pow_le_pow_left₀ h₁.le h₂ 2,
    mul_le_mul hs sin_cut (by norm_num) (by positivity)]

/-- The two-degree exclusion protects the inner radius. At the other end,
a chord bound for the squared norm protects the outer radius. -/
theorem step_bounds {d t : ℝ} (hl : 0.05 ≤ d) (hh : d ≤ 1.98)
    (ht : π / 90 ≤ |t|) (ht' : |t| ≤ 29 * π / 90) :
    0.05 ^ 2 ≤ 4 + d ^ 2 - 4 * d * Real.cos t ∧
      4 + d ^ 2 - 4 * d * Real.cos t ≤ 1.98 ^ 2 := by
  rw [← Real.cos_abs]
  constructor
  · have hs := sin_cut.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ht)
    nlinarith [sq_nonneg (d - 2 * Real.cos |t|), Real.sin_sq_add_cos_sq |t|]
  · have hc := cos_cut.trans (Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg t) (by linarith [Real.pi_pos]) ht')
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

end TDCSG.Supercritical.Height

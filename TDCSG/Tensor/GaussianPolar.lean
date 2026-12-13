/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GaussianCut
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian normalization by polar integration

For a degree-one radial dependence the Jacobian gives a second power of
the radius. The remaining angular variable runs over a full circle.
-/

@[expose] public section

open Real MeasureTheory Set

namespace TDCSG.Tensor

/-- The density has total mass one against complex Lebesgue area. -/
theorem integral_gaussianDensity : (∫ g, gaussianDensity g) = 1 := by
  have h := Complex.integral_exp_neg_mul_rpow (p := 2) (b := 1 / 2)
    (by norm_num) (by norm_num)
  rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    div_self (by norm_num : (2 : ℝ) ≠ 0), Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one] at h
  simp only [Real.rpow_ofNat, show ∀ r : ℝ, -(1 / 2) * r ^ 2 = -r ^ 2 / 2 by intro; ring] at h
  unfold gaussianDensity
  rw [integral_div, h]
  field_simp

private theorem radial :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-r ^ 2 / 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show -(2 + 1) / 2 = -(1 + 1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div
      (by norm_num), Real.sqrt_one, show (2 + 1) / 2 = (1 / 2 + 1 : ℝ) by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq] at h
  simp only [Real.rpow_ofNat, show ∀ r : ℝ, -(1 / 2) * r ^ 2 = -r ^ 2 / 2 by intro; ring] at h
  rw [h, Real.sqrt_mul (by positivity)]
  field_simp

private theorem angular_integral {a : ℝ → ℝ} (ha : Continuous a)
    (hp : Function.Periodic a π) :
    (∫ t in Ioo (-π) π, a t) = 2 * ∫ t in (0 : ℝ)..π, a t := by
  have h := hp.intervalIntegral_add_eq (-π) 0
  rw [neg_add_cancel, zero_add] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable (-π) 0)
      (ha.intervalIntegrable 0 π), h, two_mul]

/-- Normalized Gaussian average of a function homogeneous along rays
with continuous, half-turn invariant angular part. -/
theorem gaussian_polar {f : ℂ → ℝ} {a : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → ∀ t, f (Complex.polarCoord.symm (r, t)) = r * a t)
    (ha : Continuous a) (hp : Function.Periodic a π) :
    √(2 * π) / 2 * (∫ g : ℂ, gaussianDensity g * f g) = (∫ t in (0 : ℝ)..π, a t) / 2 := by
  have he : (∫ g : ℂ, gaussianDensity g * f g) =
      (∫ r in Ioi (0 : ℝ), r ^ 2 * exp (-r ^ 2 / 2)) *
        (∫ t in Ioo (-π) π, a t) / (2 * π) := by
    rw [← Complex.integral_comp_polarCoord_symm, show polarCoord.target =
        Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl,
      ← setIntegral_prod_mul, ← integral_div]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, t⟩ h
    dsimp only
    rw [smul_eq_mul, gaussianDensity, Complex.norm_polarCoord_symm, hf r h.1 t]
    simp only [sq_abs]
    ring
  rw [he, radial, angular_integral ha hp]
  have h := Real.sq_sqrt (by positivity : 0 ≤ 2 * π)
  field_simp
  nlinarith [congrArg (fun y ↦ y * ∫ t in (0 : ℝ)..π, a t) h]

private theorem gaussian_integrable_of_ne {f : ℂ → ℝ} {a : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → ∀ t, f (Complex.polarCoord.symm (r, t)) = r * a t)
    (ha : Continuous a) (hp : Function.Periodic a π)
    (hn : (∫ t in (0 : ℝ)..π, a t) ≠ 0) :
    Integrable (fun g ↦ gaussianDensity g * f g) := by
  by_contra h
  have he := gaussian_polar hf ha hp
  rw [integral_undef h, mul_zero] at he
  exact hn (by linarith)

/-- Integrability also when the signed angular integral vanishes.
Adding a radial term gives two nonzero averages whose difference is the target. -/
theorem gaussian_integrable {f : ℂ → ℝ} {a : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → ∀ t, f (Complex.polarCoord.symm (r, t)) = r * a t)
    (ha : Continuous a) (hp : Function.Periodic a π) :
    Integrable (fun g ↦ gaussianDensity g * f g) := by
  by_cases hn : (∫ t in (0 : ℝ)..π, a t) = 0
  · have h₁ := gaussian_integrable_of_ne (f := fun g ↦ ‖g‖) (a := fun _ ↦ 1)
      (fun r hr t ↦ by rw [Complex.norm_polarCoord_symm]; simp [abs_of_pos hr])
      continuous_const (fun _ ↦ rfl) (by simp [pi_ne_zero])
    have h₂ := gaussian_integrable_of_ne (f := fun g ↦ f g + ‖g‖) (a := fun t ↦ a t + 1)
      (fun r hr t ↦ by rw [hf r hr t, Complex.norm_polarCoord_symm]; simp [abs_of_pos hr, mul_add])
      (ha.add continuous_const) (fun t ↦ congrArg (· + 1) (hp t)) (by
        rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) intervalIntegrable_const, hn]
        simp [pi_ne_zero])
    simpa [mul_add] using h₂.sub' h₁
  exact gaussian_integrable_of_ne hf ha hp hn

end TDCSG.Tensor

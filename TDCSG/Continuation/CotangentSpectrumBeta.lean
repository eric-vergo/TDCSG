/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Mellin integrals of the rational kernels

The positive-ray integrals reduce to Euler's beta integral by the fractional
linear substitution and, for the squared denominator, the square map.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TDCSG.Continuation.CotangentSpectrum

noncomputable section

private def fractional (x : ℝ) := x / (1 - x)

private theorem fractional_image : fractional '' Ioo 0 1 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro ht
    have ht' : 0 < t := ht
    refine ⟨t / (1 + t), ⟨div_pos ht' (by positivity), ?_⟩, ?_⟩
    · exact (div_lt_one (by positivity)).mpr (by linarith)
    · unfold fractional
      field_simp
      ring

private theorem fractional_deriv (x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivWithinAt fractional ((1 - x) ^ 2)⁻¹ (Ioo 0 1) x := by
  have h := (hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    (sub_ne_zero.mpr hx.2.ne')
  convert h.hasDerivWithinAt using 1
  · rfl
  · simp [one_div]

private theorem fractional_mono : MonotoneOn fractional (Ioo 0 1) := by
  intro x hx y hy hxy
  exact (div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).mpr (by linarith)

private theorem fractional_integrand (s : ℂ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    ((1 - x) ^ 2)⁻¹ • ((fractional x : ℂ) ^ (s - 1) * (1 + fractional x : ℂ)⁻¹) =
      (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ ((1 - s) - 1) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx.2
  have hne : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have he : (1 + fractional x : ℂ) = (1 - (x : ℂ))⁻¹ := by
    rw [fractional, ofReal_div, ofReal_sub, ofReal_one]
    field_simp
    ring
  have hp : (1 - (x : ℂ)) ^ s =
      (1 - (x : ℂ)) ^ (s - 1) * (1 - (x : ℂ)) := by
    calc
      _ = (1 - (x : ℂ)) ^ ((s - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [cpow_add _ _ hne, cpow_one]
  rw [he, inv_inv, fractional, ofReal_div, div_cpow_ofReal_nonneg hx.1.le hpos.le,
    ofReal_sub, ofReal_one, real_smul, ofReal_inv, ofReal_pow, ofReal_sub, ofReal_one,
    show (1 - s : ℂ) - 1 = -s by ring, cpow_neg,
    hp]
  field_simp

/-- The linear-denominator Euler integral on the positive ray. -/
theorem mellin_linear {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ))⁻¹) s (π / sin (π * s)) := by
  have hb : 0 < (1 - s).re := by simpa [sub_re] using sub_pos.mpr hs₁
  have heq : ∀ x ∈ Ioo (0 : ℝ) 1,
      ((1 - x) ^ 2)⁻¹ •
        ((fractional x : ℂ) ^ (s - 1) * (1 + fractional x : ℂ)⁻¹) =
        (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ ((1 - s) - 1) :=
    fractional_integrand s
  have hβ := (betaIntegral_convergent hs₀ hb).1.congr_set_ae Ioo_ae_eq_Ioc
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, ← fractional_image]
    refine (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      fractional_deriv fractional_mono _).mpr ?_
    exact hβ.congr_fun (fun x hx ↦ (heq x hx).symm) measurableSet_Ioo
  · rw [mellin, ← fractional_image, integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioo fractional_deriv fractional_mono]
    simp only [smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← betaIntegral]
    have hg := Gamma_mul_Gamma_eq_betaIntegral hs₀ hb
    simpa only [show s + (1 - s) = 1 by ring, Gamma_one, one_mul, Gamma_mul_Gamma_one_sub]
      using hg.symm

/-- The squared-denominator Euler integral on the positive ray. -/
theorem mellin_square {s : ℂ} (hs₀ : 0 < s.re) (hs₂ : s.re < 2) :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2)⁻¹) s (π / (2 * sin (π * (s / 2)))) := by
  have h₀ : 0 < (s / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
    linarith
  have h₁ : (s / 2).re < 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
    linarith
  obtain ⟨hconv, hval⟩ := mellin_linear h₀ h₁
  have he (t : ℝ) : ((t ^ (2 : ℝ) : ℝ) : ℂ) = (t : ℂ) ^ 2 := by
    rw [Real.rpow_two, ofReal_pow]
  have hconv' := (MellinConvergent.comp_rpow (a := (2 : ℝ)) (s := s) (by norm_num)).mpr
    (by simpa using hconv : MellinConvergent (fun t : ℝ ↦ (1 + (t : ℂ))⁻¹) (s / (2 : ℝ)))
  refine ⟨by simpa only [he] using hconv', ?_⟩
  have ht := mellin_comp_rpow (fun t : ℝ ↦ (1 + (t : ℂ))⁻¹) s (2 : ℝ)
  simp only [he, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), real_smul, ofReal_inv,
    ofReal_ofNat] at ht
  rw [ht, hval]
  ring

end

end TDCSG.Continuation.CotangentSpectrum

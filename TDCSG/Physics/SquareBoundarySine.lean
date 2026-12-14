/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonvanishing of the even modes of the absolute sine
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology AddCircle MeasureTheory
open scoped Real

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Absolute projection along one edge. -/
def blade (w : ℂ) : C(Angle, ℂ) :=
  ⟨fun a ↦ Complex.ofReal |(w * (a.toCircle : ℂ)).im|, by
    have h : Continuous (fun a : Angle ↦ (a.toCircle : ℂ)) :=
      continuous_subtype_val.comp continuous_toCircle
    fun_prop⟩

theorem angle_exp (x : ℝ) : (toCircle (x : Angle) : ℂ) = Complex.exp (x * Complex.I) := by
  rw [toCircle_apply_mk, div_self (show 2 * π ≠ 0 by positivity), one_mul, Circle.coe_exp]

theorem angle_pi : (toCircle (π : Angle) : ℂ) = -1 :=
  (angle_exp _).trans Complex.exp_pi_mul_I

private theorem half_wave (n : ℕ) (x : ℝ) :
    wave n (x : Angle) = _root_.fourier (-(n : ℤ)) (x : AddCircle (π - 0)) := by
  rw [fourier_apply, toCircle_zsmul, zpow_neg, zpow_natCast, Circle.coe_inv_eq_conj,
    Circle.coe_pow]
  simp only [wave, ContinuousMap.coe_mk, angle_exp, map_pow]
  rw [toCircle_apply_mk, Circle.coe_exp]
  have ht : 2 * π / (π - 0) * x = 2 * x := by field_simp; ring
  rw [ht, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, two_mul, Complex.exp_add,
    map_mul, sq]

private theorem sine_period (n : ℕ) (x : ℝ) :
    (wave n * blade 1) ((x + π : ℝ) : Angle) = (wave n * blade 1) (x : Angle) := by
  simp [wave, blade, toCircle_add, Circle.coe_mul, angle_pi]

theorem mode_blade_one (n : ℕ) :
    mode n (blade 1) = fourierCoeffOn Real.pi_pos (fun x ↦ (Real.sin x : ℂ)) n := by
  let f (x : ℝ) := (wave n * blade 1) (x : Angle)
  have hc : Continuous f := (wave n * blade 1).continuous.comp (by fun_prop)
  have hi : ∫ x in (0 : ℝ)..2 * π, f x = 2 * ∫ x in (0 : ℝ)..π, f x := by
    have he := intervalIntegral.integral_comp_add_right (a := 0) (b := π) f π
    simp only [f, sine_period, zero_add] at he
    rw [two_mul π, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ π) (hc.intervalIntegrable _ _), two_mul]
    exact congrArg (_ + ·) he.symm
  have hm : mode n (blade 1) = fourierCoeff (wave n * blade 1) 0 := by
    change mean (wave n * blade 1) = _
    simp [mean, fourierCoeff]
  have hs : ∫ x in (0 : ℝ)..π, f x =
      ∫ x in (0 : ℝ)..π, _root_.fourier (-(n : ℤ)) (x : AddCircle (π - 0)) •
        (Real.sin x : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    simp only [f, ContinuousMap.mul_apply, blade, ContinuousMap.coe_mk, angle_exp,
      one_mul, Complex.exp_ofReal_mul_I_im, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2), half_wave, smul_eq_mul]
  rw [hm, fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, zero_add, Complex.real_smul]
  rw [hi, hs, sub_zero]
  push_cast
  ring

/-- Two integrations by parts leave a nonzero endpoint contribution. -/
theorem blade_one_ne {n : ℕ} (hn : 0 < n) : mode n (blade 1) ≠ 0 := by
  rw [mode_blade_one]
  intro hs
  have h : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let S (x : ℝ) : ℂ := Real.sin x
  let C (x : ℝ) : ℂ := Real.cos x
  have hc := fourierCoeffOn_of_hasDerivAt Real.pi_pos (f := S) (f' := C) h
    (fun x _ ↦ (Real.hasDerivAt_sin x).ofReal_comp)
    ((show Continuous C by unfold C; fun_prop).intervalIntegrable _ _)
  have hd := fourierCoeffOn_of_hasDerivAt Real.pi_pos (f := C) (f' := fun x ↦ (-1) * S x) h
    (fun x _ ↦ by simpa [S, C] using (Real.hasDerivAt_cos x).ofReal_comp)
    ((show Continuous (fun x ↦ (-1) * S x) by unfold S; fun_prop).intervalIntegrable _ _)
  change fourierCoeffOn Real.pi_pos S n = 0 at hs
  rw [fourierCoeffOn.const_mul, hs] at hd
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hi : ((n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h
  rw [hs, hd] at hc
  simp [S, C, hp, hn.ne', Complex.I_ne_zero] at hc
  norm_num at hc

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

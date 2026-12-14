/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.CotangentSpectrumRational
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Entire continuation of the spin functional equation

Multiplying the common-strip equations by the trigonometric factor and by
reciprocal Gamma gives two entire functions to which the identity theorem applies.
-/

@[expose] public section

open Complex Filter Finset Set
open scoped Real Topology

namespace TDCSG.Continuation.CotangentSpectrum

open ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N]

private theorem LFunction_partial_limit (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ range K, χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 (χ.LFunction s)) := by
  have hd := ((hasSum_nat_add_iff' 1).mpr
    (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum).tendsto_sum_nat
  rw [χ.LFunction_eq_LSeries hs]
  simpa only [sum_range_one, LSeries.term_zero, sub_zero, LSeries.term_of_ne_zero
    (Nat.succ_ne_zero _), Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hd

/-- Compare the ordinary partial-sum limit with the independently constructed
Mathlib continuation. -/
theorem ordinaryL_eq_LFunction (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ordinaryL χ s = χ.LFunction s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have ha : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  refine (ordinaryL_analyticOn χ hχ).eqOn_of_preconnected_of_eventuallyEq ha
    (convex_halfSpace_re_gt 0).isPreconnected htwo ?_ hs
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 2 :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hV] with z hz
  exact tendsto_nhds_unique (ordinary_dirichlet_limit χ hχ (zero_lt_one.trans hz))
    (LFunction_partial_limit χ hz)

/-- On the full right half-plane the ordinary partial sums converge to the Mathlib L-function. -/
theorem dirichlet_limit (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ range K, χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 (χ.LFunction s)) :=
  ordinaryL_eq_LFunction χ hχ hs ▸ ordinary_dirichlet_limit χ hχ hs

/-- Exponential Mellin evaluation expressed in terms of the Mathlib continuation. -/
theorem signal_mellin_exp (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : 0 < s.re) :
    HasMellin (signal χ) s
      (residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * Gamma s * χ⁻¹.LFunction s) := by
  rw [← ordinaryL_eq_LFunction χ⁻¹ (primitive_ne_one hN hχ.inv) hs]
  exact signal_mellin_exp_ordinary χ hN hχ hs

/-- The even functional equation through the two evaluations of the same observation. -/
theorem functional_equation_even (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (h : χ (-1) = 1) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * Gamma s * χ⁻¹.LFunction s =
      (2 * cos (π * (s / 2)))⁻¹ * χ.LFunction (1 - s) := by
  have hs : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  rw [← ordinaryL_eq_LFunction χ⁻¹ (primitive_ne_one hN hχ.inv) hs₀,
    ← ordinaryL_eq_LFunction χ (primitive_ne_one hN hχ) hs]
  exact functional_equation_even_ordinary χ hN hχ h hs₀ hs₁

/-- The odd functional equation through the two evaluations of the same observation. -/
theorem functional_equation_odd (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (h : χ (-1) = -1) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * Gamma s * χ⁻¹.LFunction s =
      (-I / (2 * sin (π * (s / 2)))) * χ.LFunction (1 - s) := by
  have hs : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  rw [← ordinaryL_eq_LFunction χ⁻¹ (primitive_ne_one hN hχ.inv) hs₀,
    ← ordinaryL_eq_LFunction χ (primitive_ne_one hN hχ) hs]
  exact functional_equation_odd_ordinary χ hN hχ h hs₀ hs₁

private theorem extend_equation (χ : DirichletCharacter ℂ N) (hN : 1 < N)
    (hχ : χ.IsPrimitive) {a : ℂ → ℂ} {b : ℂ} (ha : Differentiable ℂ a)
    (haz : a (1 / 2) ≠ 0)
    (hstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * Gamma s * χ⁻¹.LFunction s =
        (b / a s) * χ.LFunction (1 - s))
    (s : ℂ) :
    a s * (residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * χ⁻¹.LFunction s) =
      b * χ.LFunction (1 - s) / Gamma s := by
  let f (z : ℂ) := a z * (residue χ (-1) * (decay N : ℂ)⁻¹ ^ z * χ⁻¹.LFunction z)
  let g (z : ℂ) := b * χ.LFunction (1 - z) / Gamma z
  have hpow : Differentiable ℂ (fun z : ℂ ↦ (decay N : ℂ)⁻¹ ^ z) := fun z ↦
    differentiableAt_id.const_cpow (Or.inl (inv_ne_zero (ofReal_ne_zero.mpr (decay_pos N).ne')))
  have hf : AnalyticOnNhd ℂ f univ :=
    (ha.mul ((differentiable_const _).mul hpow |>.mul
      (χ⁻¹.differentiable_LFunction (primitive_ne_one hN hχ.inv)))).differentiableOn.analyticOnNhd
      isOpen_univ
  have hg : AnalyticOnNhd ℂ g univ := by
    simp only [g, div_eq_mul_inv]
    exact (((differentiable_const b).mul
      ((χ.differentiable_LFunction (primitive_ne_one hN hχ)).comp
        ((differentiable_const (1 : ℂ)).sub differentiable_id))).mul
          differentiable_one_div_Gamma).differentiableOn.analyticOnNhd isOpen_univ
  have h0 : {z : ℂ | 0 < z.re} ∈ 𝓝 ((1 : ℂ) / 2) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num [div_re])
  have h1 : {z : ℂ | z.re < 1} ∈ 𝓝 ((1 : ℂ) / 2) :=
    (isOpen_lt continuous_re continuous_const).mem_nhds (by norm_num [div_re])
  have hne : {z : ℂ | a z ≠ 0} ∈ 𝓝 ((1 : ℂ) / 2) :=
    (isOpen_ne_fun ha.continuous continuous_const).mem_nhds haz
  have heq : f =ᶠ[𝓝 ((1 : ℂ) / 2)] g := by
    filter_upwards [h0, h1, hne] with z hz₀ hz₁ hza
    have hΓ := Gamma_ne_zero_of_re_pos hz₀
    change f z = _ / _
    apply (eq_div_iff hΓ).mpr
    calc
      _ = a z * (residue χ (-1) * (decay N : ℂ)⁻¹ ^ z * Gamma z * χ⁻¹.LFunction z) := by
        unfold f
        ring
      _ = _ := by
        rw [hstrip z hz₀ hz₁]
        have hz' : a z ≠ 0 := hza
        field_simp
  exact congrFun (hf.eq_of_eventuallyEq hg heq) s

/-- Entire form of the even functional equation with the two meromorphic factors cleared. -/
theorem functional_equation_even_entire (χ : DirichletCharacter ℂ N) (hN : 1 < N)
    (hχ : χ.IsPrimitive) (h : χ (-1) = 1) (s : ℂ) :
    (2 * cos (π * (s / 2))) *
        (residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * χ⁻¹.LFunction s) =
      χ.LFunction (1 - s) / Gamma s := by
  have hne : cos (π * (((1 : ℂ) / 2) / 2)) ≠ 0 := by
    have hp : 0 < Real.cos (π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [show (π : ℂ) * (((1 : ℂ) / 2) / 2) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cos]
    exact ofReal_ne_zero.mpr hp.ne'
  simpa only [one_div, one_mul] using
    extend_equation χ hN hχ (a := fun z ↦ 2 * cos (π * (z / 2))) (b := 1)
      (by fun_prop) (mul_ne_zero two_ne_zero hne)
      (fun z hz₀ hz₁ ↦ by
        simpa only [one_div] using functional_equation_even χ hN hχ h hz₀ hz₁) s

/-- Entire form of the odd functional equation with the two meromorphic factors cleared. -/
theorem functional_equation_odd_entire (χ : DirichletCharacter ℂ N) (hN : 1 < N)
    (hχ : χ.IsPrimitive) (h : χ (-1) = -1) (s : ℂ) :
    (2 * sin (π * (s / 2))) *
        (residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * χ⁻¹.LFunction s) =
      -I * χ.LFunction (1 - s) / Gamma s := by
  have hne : sin (π * (((1 : ℂ) / 2) / 2)) ≠ 0 := by
    have hp : 0 < Real.sin (π / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show (π : ℂ) * (((1 : ℂ) / 2) / 2) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_sin]
    exact ofReal_ne_zero.mpr hp.ne'
  exact extend_equation χ hN hχ (a := fun z ↦ 2 * sin (π * (z / 2))) (b := -I)
    (by fun_prop) (mul_ne_zero two_ne_zero hne)
    (fun _ hz₀ hz₁ ↦ functional_equation_odd χ hN hχ h hz₀ hz₁) s

end

end TDCSG.Continuation.CotangentSpectrum

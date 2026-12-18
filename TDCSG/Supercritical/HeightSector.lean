/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.MixedHeightBasic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Sector certificates for mixed-order height escape -/

public section

open Complex TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Height.Mixed

/-- An integer upper bound on one hundred times the slope of the nearest-root sector. -/
@[expose] def slopeBound (a : ℕ) : ℕ :=
  if 13 ≤ a then 25 else if 11 ≤ a then 30 else if 9 ≤ a then 37 else if 8 ≤ a then 42 else 49

/-- A conjugate displacement available from four legal switches in the unit orientation. -/
@[expose] def Gain (a b k : ℕ) (z u : ℂ) : Prop :=
  ∃ e f g h : ℂ, e ^ a = 1 ∧ Safe (2 * e - z) ∧
    (f / e) ^ b = 1 ∧ Safe (2 * f - (2 * e - z)) ∧
    (g / f) ^ a = 1 ∧ Safe (2 * g - (2 * f - (2 * e - z))) ∧
    (h / g) ^ b = 1 ∧ Safe (2 * h - (2 * g - (2 * f - (2 * e - z)))) ∧
    u = f ^ k - e ^ k + (h ^ k - g ^ k)

/-- The oriented area of a pair of complex vectors. -/
@[expose] def det (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Three available displacements with the origin in the interior of their triangle. -/
@[expose] def Triple (a b k : ℕ) (z : ℂ) : Prop :=
  ∃ u v w : ℂ, Gain a b k z u ∧ Gain a b k z v ∧ Gain a b k z w ∧
    0 < det u v ∧ 0 < det v w ∧ 0 < det w u

private lemma sin_upper {t : ℝ} (hl : 0 ≤ t) (hh : t ≤ 0.45) :
    Real.sin t ≤ t * (1 - 0.12 * t ^ 2) := by
  have hq : 0 ≤ t / 4 := by positivity
  have hsq : (t / 4) ^ 2 ≤ (0.45 / 4) ^ 2 :=
    (sq_le_sq₀ hq (by norm_num)).mpr (by linarith)
  have hsin : 0.99 * (t / 4) ≤ Real.sin (t / 4) := by
    nlinarith [Real.sin_ge_sub_cube hq, mul_le_mul_of_nonneg_right hsq hq]
  have hsinSq := (sq_le_sq₀ (by positivity) (by linarith)).mpr hsin
  have hcos : Real.cos (t / 2) ≤ 1 - 0.12 * t ^ 2 := by
    have he := Real.cos_two_mul (t / 4)
    rw [show 2 * (t / 4) = t / 2 by ring] at he
    nlinarith [Real.sin_sq_add_cos_sq (t / 4)]
  have hcos0 : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
  have he := mul_le_mul (show 2 * Real.sin (t / 2) ≤ t by
    linarith [Real.sin_le (show 0 ≤ t / 2 by positivity)]) hcos hcos0 hl
  rwa [show 2 * (t / 2) = t by ring]

private lemma sector_cos {t : ℝ} (hl : 0 ≤ t) (hh : t ≤ 0.449) : 0.9 ≤ Real.cos t := by
  have hsin : Real.sin (t / 2) ≤ 0.2245 * (1 - 0.12 * 0.2245 ^ 2) :=
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three]) (by linarith)).trans (sin_upper (by norm_num) (by norm_num))
  have hsin0 : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
  have hsq := (sq_le_sq₀ hsin0 (by norm_num)).mpr hsin
  have he := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at he
  nlinarith [Real.sin_sq_add_cos_sq (t / 2)]

private lemma angle_cap {a m : ℕ} {t B : ℝ} (ht : t ≤ π / a) (hm : m ≤ a) (hm₀ : 0 < m)
    (hB : 3.1416 / (m : ℝ) ≤ B) : t ≤ B := by
  calc
    t ≤ π / a := ht
    _ ≤ π / m := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hm₀)
      (by exact_mod_cast hm)
    _ ≤ 3.1416 / m := div_le_div_of_nonneg_right Real.pi_lt_d4.le (by positivity)
    _ ≤ B := hB

private lemma slope_le_of_angle_cap {t B C : ℝ} (ht : 0 ≤ t) (hB : t ≤ B) (hB' : B ≤ 0.45)
    (hC : 0 ≤ C) (h : 100 * (B * (1 - 0.12 * B ^ 2)) ≤ C * (1 - B ^ 2 / 2)) :
    100 * Real.sin t ≤ C * Real.cos t := by
  have hB₀ := ht.trans hB
  have hs := (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three]) hB).trans (sin_upper hB₀ hB')
  have hc : 1 - B ^ 2 / 2 ≤ Real.cos t := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t), (sq_le_sq₀ ht hB₀).mpr hB]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans
    (h.trans (mul_le_mul_of_nonneg_left hc hC))

private lemma sector_slope {a : ℕ} (ha : 7 ≤ a) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π / a) :
    100 * Real.sin t ≤ (slopeBound a : ℝ) * Real.cos t := by
  by_cases h₁ : 13 ≤ a
  · simpa [slopeBound, h₁] using
      (slope_le_of_angle_cap ht (angle_cap ht' h₁ (by decide) (B := 0.243) (by norm_num))
        (by norm_num) (C := 25) (by norm_num) (by norm_num))
  by_cases h₂ : 11 ≤ a
  · simpa [slopeBound, h₁, h₂] using
      (slope_le_of_angle_cap ht (angle_cap ht' h₂ (by decide) (B := 0.287) (by norm_num))
        (by norm_num) (C := 30) (by norm_num) (by norm_num))
  by_cases h₃ : 9 ≤ a
  · simpa [slopeBound, h₁, h₂, h₃] using
      (slope_le_of_angle_cap ht (angle_cap ht' h₃ (by decide) (B := 0.35) (by norm_num))
        (by norm_num) (C := 37) (by norm_num) (by norm_num))
  by_cases h₄ : 8 ≤ a
  · simpa [slopeBound, h₁, h₂, h₃, h₄] using
      (slope_le_of_angle_cap ht (angle_cap ht' h₄ (by decide) (B := 0.394) (by norm_num))
        (by norm_num) (C := 42) (by norm_num) (by norm_num))
  · simpa [slopeBound, h₁, h₂, h₃, h₄] using
      (slope_le_of_angle_cap ht (angle_cap ht' ha (by decide) (B := 0.449) (by norm_num))
        (by norm_num) (C := 49) (by norm_num) (by norm_num))

private lemma sector_coordinates {a : ℕ} (ha : 7 ≤ a) {x : ℂ} {d t : ℝ}
    (hx : x = (d : ℂ) * exp (t * I)) (hd : 0.05 ≤ d) (hs : Safe x)
    (ht : 0 ≤ t) (ht' : t ≤ π / a) :
    0.045 ≤ x.re ∧ x.re ≤ 1.98 ∧ 0 ≤ x.im ∧ 100 * x.im ≤ (slopeBound a : ℝ) * x.re := by
  have ht'' := angle_cap ht' ha (by decide) (B := 0.449) (by norm_num)
  have hr : x.re = d * Real.cos t := by rw [hx, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, exp_ofReal_mul_I_re]
  have hi : x.im = d * Real.sin t := by rw [hx, mul_im, ofReal_re, ofReal_im, zero_mul,
    add_zero, exp_ofReal_mul_I_im]
  refine ⟨?_, (Complex.re_le_norm _).trans hs.2, ?_, ?_⟩
  · rw [hr]
    linarith [mul_le_mul hd (sector_cos ht ht'') (by norm_num) (by positivity)]
  · rw [hi]
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi ht
      (by linarith [Real.pi_gt_three]))
  · rw [hr, hi]
    nlinarith [mul_le_mul_of_nonneg_left (sector_slope ha ht ht') (by positivity : 0 ≤ d)]

private lemma safe_conj {x : ℂ} : Safe (conj x) ↔ Safe x := by simp [Safe]

private lemma gain_conj {a b k : ℕ} {z u : ℂ} (h : Gain a b k z u) :
    Gain a b k (conj z) (conj u) := by
  obtain ⟨e, f, g, w, he, he', hf, hf', hg, hg', hw, hw', hu⟩ := h
  refine ⟨conj e, conj f, conj g, conj w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg conj he
  · simpa only [map_mul, map_sub, map_ofNat] using safe_conj.mpr he'
  · simpa using congrArg conj hf
  · simpa only [map_mul, map_sub, map_ofNat] using safe_conj.mpr hf'
  · simpa using congrArg conj hg
  · simpa only [map_mul, map_sub, map_ofNat] using safe_conj.mpr hg'
  · simpa using congrArg conj hw
  · simpa only [map_mul, map_sub, map_ofNat] using safe_conj.mpr hw'
  · simpa using congrArg conj hu

private lemma det_conj (u v : ℂ) : det (conj v) (conj u) = det u v := by
  simp [det]
  ring

private lemma triple_conj {a b k : ℕ} {z : ℂ} (h : Triple a b k z) : Triple a b k (conj z) := by
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, hwu⟩ := h
  exact ⟨conj v, conj u, conj w, gain_conj hv, gain_conj hu, gain_conj hw,
    by rwa [det_conj], by rwa [det_conj], by rwa [det_conj]⟩

private lemma gain_pos {a b k : ℕ} {z s : ℂ} (h : Triple a b k z) (hs : s ≠ 0) :
    ∃ u : ℂ, Gain a b k z u ∧ 0 < (s * u).re := by
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, hwu⟩ := h
  by_contra! hn
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hvw.le (hn u hu)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hwu.le (hn v hv)
  have h₃ := mul_nonpos_of_nonneg_of_nonpos huv.le (hn w hw)
  have he : det v w * (s * u).re + det w u * (s * v).re + det u v * (s * w).re = 0 := by
    simp only [det, mul_re]
    ring
  have hu₀ : (s * u).re = 0 :=
    (mul_eq_zero.mp (by linarith : det v w * (s * u).re = 0)).resolve_left hvw.ne'
  have hv₀ : (s * v).re = 0 :=
    (mul_eq_zero.mp (by linarith : det w u * (s * v).re = 0)).resolve_left hwu.ne'
  rw [mul_re] at hu₀ hv₀
  have hsre : s.re * det u v = 0 := by
    unfold det
    linear_combination v.im * hu₀ - u.im * hv₀
  have hsim : s.im * det u v = 0 := by
    unfold det
    linear_combination v.re * hu₀ - u.re * hv₀
  exact hs (Complex.ext ((mul_eq_zero.mp hsre).resolve_right huv.ne')
    ((mul_eq_zero.mp hsim).resolve_right huv.ne'))

/-- A three-displacement certificate on the upper half of the nearest-root sector
produces a positive conjugate height gain at every oriented annulus point. -/
theorem twoOrFourSwitches_of_triple {a b k : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b)
    (h : ∀ z : ℂ, 0.045 ≤ z.re → z.re ≤ 1.98 → 0 ≤ z.im →
      100 * z.im ≤ (slopeBound a : ℝ) * z.re → Safe z → Triple a b k z) :
    TwoOrFourSwitches a b k := by
  intro v z hv hz
  have hL : 0 < a.lcm b := Nat.lcm_pos (by omega) (by omega)
  have hvn := Complex.norm_eq_one_of_pow_eq_one hv hL.ne'
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hvn.trans_ne one_ne_zero)
  obtain ⟨j, δ, hδ, he⟩ := nearest ha (z / v) 0
  let e₀ := Letter.factor a .a ^ j
  have he₀ : e₀ ^ a = 1 := by
    rw [show e₀ = Letter.factor a .a ^ j from rfl, ← pow_mul, mul_comm j, pow_mul,
      (isPrimitiveRoot_factor (by omega : a ≠ 0)).pow_eq_one, one_pow]
  have hen : ‖e₀‖ = 1 := Complex.norm_eq_one_of_pow_eq_one he₀ (by omega)
  let c := v * e₀
  have hcn : ‖c‖ = 1 := by simp [c, hvn, hen]
  have hc₀ : c ≠ 0 := norm_ne_zero_iff.mp (hcn.trans_ne one_ne_zero)
  let q := z / c
  have hqn : ‖q‖ = ‖z‖ := by
    change ‖z / c‖ = _
    rw [norm_div, hcn, div_one]
  have hq : Safe q := by simpa only [Safe, hqn] using hz
  have hpolar : conj q = (‖z‖ : ℂ) * exp (δ * I) := by
    have hq' : q = (z / v) / e₀ := by
      change z / (v * e₀) = _
      rw [div_div]
    rw [hq', map_div₀, ← Complex.inv_eq_conj hen, div_inv_eq_mul, mul_comm]
    simpa only [norm_div, hvn, div_one, e₀] using he
  have hδ' : |δ| ≤ π / a := by simpa using hδ
  have ht : Triple a b k q := by
    by_cases hd : 0 ≤ δ
    · have hd' : δ ≤ π / a := (le_abs_self _).trans hδ'
      have hs := safe_conj.mpr hq
      obtain ⟨h₁, h₂, h₃, h₄⟩ := sector_coordinates ha hpolar hz.1 hs hd hd'
      simpa only [conj_conj] using triple_conj (h _ h₁ h₂ h₃ h₄ hs)
    · have hd' : -δ ≤ π / a := (neg_le_abs _).trans hδ'
      have heq : q = (‖z‖ : ℂ) * exp ((-δ : ℝ) * I) := by
        simpa only [conj_conj, map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg, neg_mul,
          ofReal_neg] using congrArg conj hpolar
      obtain ⟨h₁, h₂, h₃, h₄⟩ := sector_coordinates ha heq hz.1 hq (by linarith) hd'
      exact h _ h₁ h₂ h₃ h₄ hq
  obtain ⟨u, hu, hpos⟩ := gain_pos ht (pow_ne_zero k hc₀)
  obtain ⟨e, f, g, w, he, he', hf, hf', hg, hg', hw, hw', rfl⟩ := hu
  have hc : (c / v) ^ a = 1 := by
    change (v * e₀ / v) ^ a = 1
    rwa [mul_div_cancel_left₀ _ hv₀]
  have hz' : z = c * q := (mul_div_cancel₀ z hc₀).symm
  have hs (x : ℂ) : Safe (c * x) ↔ Safe x := by simp [Safe, hcn]
  refine ⟨c * e, c * f, ?_, ?_, ?_, ?_, Or.inr ⟨c * g, c * w, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [mul_div_right_comm, mul_pow, hc, he, mul_one]
  · rw [hz']
    simpa only [mul_sub, mul_left_comm c 2] using (hs _).mpr he'
  · rwa [mul_div_mul_left _ _ hc₀]
  · rw [hz']
    simpa only [mul_sub, mul_left_comm c 2] using (hs _).mpr hf'
  · rwa [mul_div_mul_left _ _ hc₀]
  · rw [hz']
    simpa only [mul_sub, mul_left_comm c 2] using (hs _).mpr hg'
  · rwa [mul_div_mul_left _ _ hc₀]
  · rw [hz']
    simpa only [mul_sub, mul_left_comm c 2] using (hs _).mpr hw'
  · simp only [mul_pow, mul_add, mul_sub, sub_re, add_re] at hpos ⊢
    linarith

end TDCSG.Supercritical.Height.Mixed

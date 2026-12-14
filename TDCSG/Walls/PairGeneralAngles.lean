/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Thresholds
import TDCSG.Supercritical.DescentAngle
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Directions for separating a pair of sites

A first rotation aligns the pair with the positive real axis. A turn or
its inverse keeps the rotated end facing right. A third rotation close
to a half turn gives a common translation pointing into the disks.
-/

public section

open Complex TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.PairFrame

variable {n : ℕ} {v a b : ℂ}

private theorem cos_lower (hn : Admissible n n) : 0.807 ≤ Real.cos (π / n) := by
  have hn' : 5 ≤ n := by
    have h := hn.lcm
    simp only [Nat.lcm_self] at h
    omega
  have hs : 2.23 ≤ √5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / (n : ℝ) by positivity)
    (show π / 5 ≤ π by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn'))
  rw [Real.cos_pi_div_five] at hc
  linarith

private theorem root_direction (hn : Admissible n n) (v : ℂ) :
    ∃ u : ℂ, u ^ n = 1 ∧ 0.8 * ‖v‖ ≤ (u * v).re := by
  obtain ⟨i, hi⟩ := exists_nearest_power_cos hn.left_le 1 v
  let u := Letter.factor n .a ^ i
  have hu : u ^ n = 1 := by
    unfold u
    rw [← pow_mul, Nat.mul_comm, pow_mul, (isPrimitiveRoot_factor (by linarith [hn.left_le] :
      n ≠ 0)).pow_eq_one, one_pow]
  have he := Complex.norm_eq_one_of_pow_eq_one hu (by linarith [hn.left_le])
  refine ⟨u, hu, ?_⟩
  change ‖1 - u * v‖ ^ 2 ≤ _ at hi
  rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, norm_mul, he,
    one_mul, normSq_eq_norm_sq, map_one, mul_one, norm_one] at hi
  linarith [mul_le_mul_of_nonneg_left (cos_lower hn) (norm_nonneg v), norm_nonneg v]

private theorem turn_direction (hn : Admissible n n) (ha : 0.8 ≤ a.re) :
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ ζ ≠ 1 ∧ 0.24 ≤ (ζ * a).re := by
  let z := Letter.factor n .a
  have hz : IsPrimitiveRoot z n := isPrimitiveRoot_factor (by linarith [hn.left_le])
  have hne := hz.ne_one (by linarith [hn.left_le])
  have hre : 0.3 ≤ z.re := by
    change 0.3 ≤ (exp (-(2 * π * I / n))).re
    rw [show -(2 * π * I / n) = ((-(2 * (π / n)) : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul]
    nlinarith [cos_lower hn]
  have h := mul_le_mul hre ha (by norm_num) (by linarith)
  by_cases hc : 0.24 ≤ (z * a).re
  · exact ⟨z, hz.pow_eq_one, hne, hc⟩
  refine ⟨conj z, by rw [← map_pow, hz.pow_eq_one, map_one],
    fun he ↦ hne (by simpa using congrArg (starRingEnd ℂ) he), ?_⟩
  rw [mul_re] at hc
  rw [mul_re, conj_re, conj_im]
  linarith

private theorem shift_direction (hn : Admissible n n) (ha : ‖a‖ = 1) (ha' : 0.8 ≤ a.re)
    (hb : 0.24 ≤ b.re) :
    ∃ e : ℂ, (-e) ^ n = 1 ∧ ‖e‖ = 1 ∧
      0.19 ≤ (a * conj e).re ∧ 0.19 ≤ (b * conj e).re := by
  obtain ⟨u, hu, hure⟩ := root_direction hn (-1)
  have h : 0.8 ≤ (-u).re := by simpa using hure
  obtain ⟨e, he, hre, him⟩ : ∃ e : ℂ, (-e) ^ n = 1 ∧ 0.8 ≤ e.re ∧ 0 ≤ b.im * e.im := by
    by_cases hs : 0 ≤ b.im * (-u).im
    · exact ⟨-u, by simpa using hu, h, hs⟩
    · exact ⟨conj (-u), by rw [← map_neg, neg_neg, ← map_pow, hu, map_one], by rwa [conj_re],
        by rw [conj_im, mul_neg]; linarith⟩
  have he' : ‖e‖ = 1 := by
    simpa using Complex.norm_eq_one_of_pow_eq_one he (by linarith [hn.left_le])
  have bound (w : ℂ) (hw : ‖w‖ = 1) (hw' : 0.8 ≤ w.re) : |w.im| ≤ 0.6 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [← sq_norm_sub_sq_re, hw]
    nlinarith
  refine ⟨e, he, he', ?_, ?_⟩
  · have hi : |a.im * e.im| ≤ 0.6 * 0.6 := by
      rw [abs_mul]
      exact mul_le_mul (bound a ha ha') (bound e he' hre) (abs_nonneg _) (by norm_num)
    rw [mul_re, conj_re, conj_im]
    linarith [(abs_le.mp hi).1, mul_le_mul ha' hre (by norm_num) (by linarith)]
  · rw [mul_re, conj_re, conj_im]
    linarith [mul_le_mul hb hre (by norm_num) (by linarith)]

/-- The two unit directions `a` and `ζ * a` both have positive projection onto
the real axis and onto `e`. The negative of `e` is an allowed rotation. -/
theorem pair_directions (hn : Admissible n n) (hv : v ≠ 0) :
    ∃ u ζ e a : ℂ, u ^ n = 1 ∧ ζ ^ n = 1 ∧ ζ ≠ 1 ∧ (-e) ^ n = 1 ∧
      u * v = (‖v‖ : ℂ) * a ∧ ‖e‖ = 1 ∧ ‖a‖ = 1 ∧ ‖ζ * a‖ = 1 ∧
      0.8 ≤ a.re ∧ 0.24 ≤ (ζ * a).re ∧ 0.19 ≤ (a * conj e).re ∧
      0.19 ≤ (ζ * a * conj e).re := by
  obtain ⟨u, hu, h⟩ := root_direction hn v
  have hn' : n ≠ 0 := by linarith [hn.left_le]
  have hv' := norm_pos_iff.mpr hv
  let a := u * v / ‖v‖
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_div, norm_mul, Complex.norm_eq_one_of_pow_eq_one hu hn',
      one_mul, Complex.norm_of_nonneg hv'.le, div_self hv'.ne']
  have ha' : 0.8 ≤ a.re := by unfold a; rwa [div_ofReal_re, le_div_iff₀ hv']
  obtain ⟨ζ, hz, hne, hb⟩ := turn_direction hn ha'
  obtain ⟨e, he, he', he₁, he₂⟩ := shift_direction hn ha ha' hb
  refine ⟨u, ζ, e, a, hu, hz, hne, he, ?_, he', ha, ?_, ha', hb, he₁, he₂⟩
  · exact (mul_div_cancel₀ _ (show (‖v‖ : ℂ) ≠ 0 by exact_mod_cast hv'.ne')).symm
  · rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hz hn', ha, one_mul]

end TDCSG.Supercritical.PairFrame

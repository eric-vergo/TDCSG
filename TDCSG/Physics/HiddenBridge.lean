/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.HiddenWalk

/-!
# The last intermediate disk is covered too

Relative to the final right centre, five earlier tests lie in directions at
most 18 degrees from a regular pentagon. A sixth disk covers the inner ball.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Five.Hidden

private noncomputable def chord := zeta - zeta ^ 2

private theorem chord_bounds :
    1 ≤ ‖chord‖ ∧ ‖chord‖ ≤ 1.18 ∧ 1.11 ≤ chord.re ∧ |chord.im| ≤ 0.37 := by
  have hr : chord.re = φ - 1 / 2 := by
    rw [chord, sub_re, re_zeta, re_zeta_sq]
    ring
  have hn : ‖chord‖ ^ 2 = 3 - φ := by
    rw [show chord = zeta * (1 - zeta) by unfold chord; ring, norm_mul, norm_zeta, one_mul,
      Complex.sq_norm, normSq_sub, map_one, normSq_eq_norm_sq, norm_zeta, one_mul,
      conj_re, re_zeta]
    ring
  obtain ⟨a, b⟩ := phi_bounds
  refine ⟨by nlinarith [norm_nonneg chord], by nlinarith, by linarith, ?_⟩
  rw [Complex.sq_norm, normSq_apply] at hn
  rw [abs_le]
  constructor <;> nlinarith

private theorem perturbed (w q : ℂ) (hw : 4 * ‖w‖ ≤ 5 * w.re)
    (hq : q = 1 ∨ q = chord ∨ q = conj chord) :
    1 ≤ ‖q‖ ∧ ‖q‖ ≤ 1.18 ∧ 0.56 * ‖w‖ * ‖q‖ ≤ (w * conj q).re := by
  rcases hq with rfl | hq
  · simp only [norm_one, le_refl, map_one, mul_one, true_and]
    constructor <;> linarith [norm_nonneg w]
  have e : 1 ≤ ‖q‖ ∧ ‖q‖ ≤ 1.18 ∧ 1.11 ≤ q.re ∧ |q.im| ≤ 0.37 := by
    rcases hq with rfl | rfl
    · exact chord_bounds
    · simpa only [Complex.norm_conj, conj_re, conj_im, abs_neg] using chord_bounds
  obtain ⟨a, b, c, d⟩ := e
  have hi : |w.im| ≤ 0.6 * ‖w‖ := by
    have hn := Complex.sq_norm w
    rw [normSq_apply] at hn
    have hp := pow_le_pow_left₀ (by positivity) hw 2
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg w]
  refine ⟨a, b, ?_⟩
  rw [mul_re, conj_re, conj_im]
  have p := mul_le_mul hi d (abs_nonneg _) (by positivity)
  rw [← abs_mul] at p
  nlinarith only [(neg_le_abs _).trans p, hw, norm_nonneg w,
    mul_le_mul_of_nonneg_left c (show 0 ≤ w.re by linarith [norm_nonneg w]),
    mul_le_mul_of_nonneg_left b (norm_nonneg w)]

private theorem choose_centre (j : ℕ) (hj : j < 5) :
    ∃ q : ℂ, (q = 1 ∨ q = chord ∨ q = conj chord) ∧
      2 + -2 * zeta ^ j * q ∈ rim ++ bridges := by
  have h : conj chord = zeta ^ 4 - zeta ^ 3 := by
    rw [chord, map_sub, conj_zeta, conj_zeta_sq]
  interval_cases j
  · refine ⟨conj chord, .inr (.inr rfl), ?_⟩
    rw [show (2 : ℂ) + -2 * zeta ^ 0 * conj chord = ray 3 + 2 by rw [h, ray]; ring]
    simp [bridges]
  · refine ⟨1, .inl rfl, ?_⟩
    rw [show (2 : ℂ) + -2 * zeta ^ 1 * 1 = ray 0 by rw [ray]; ring]
    simp [rim]
  · refine ⟨1, .inl rfl, ?_⟩
    rw [show (2 : ℂ) + -2 * zeta ^ 2 * 1 = ray 0 + ray 1 by unfold ray; ring]
    simp [rim]
  · refine ⟨conj chord, .inr (.inr rfl), ?_⟩
    rw [show (2 : ℂ) + -2 * zeta ^ 3 * conj chord = ray 1 + 2 by
      rw [h, ray]
      linear_combination 2 * zeta * (1 - zeta) * zeta_pow_five]
    simp [bridges]
  · refine ⟨chord, .inr (.inl rfl), ?_⟩
    rw [show (2 : ℂ) + -2 * zeta ^ 4 * chord = 2 * zeta by
      rw [chord]
      linear_combination -2 * (1 - zeta) * zeta_pow_five]
    simp [bridges]

private theorem close {r : ℝ} {z p : ℂ} (hr : √(3 + φ) ≤ r)
    (hz : ‖z‖ ≤ r) (ht : 1.3 ≤ ‖z‖) (hl : 2 ≤ ‖p‖) (hu : ‖p‖ ≤ 2.36)
    (hd : 0.56 * ‖z‖ * ‖p‖ ≤ (z * conj p).re) : ‖z - p‖ < r := by
  have hr' := Real.sqrt_le_iff.mp hr
  apply (sq_lt_sq₀ (norm_nonneg _) hr'.1).mp
  rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq]
  by_cases h : 2.14 ≤ ‖z‖
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz 2,
      mul_pos (show 0 < ‖p‖ by linarith) (show 0 < 1.12 * ‖z‖ - ‖p‖ by linarith)]
  · have ht' := le_of_not_ge h
    nlinarith only [hr'.2, phi_bounds.1, ht', hu,
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl), hd]

/-- Strict cover of the right disk by earlier tests. -/
theorem bridge_covered {r : ℝ} (hr : √(3 + φ) ≤ r) {x : ℂ} (hx : ‖x - 2‖ ≤ r) :
    ∃ p ∈ rim ++ bridges, ‖x - p‖ < r := by
  by_cases ht : 1.3 ≤ ‖x - 2‖
  · obtain ⟨j, hj, hd⟩ := best_ray (x - 2) (-2)
    obtain ⟨q, hq, hm⟩ := choose_centre j hj
    refine ⟨_, hm, ?_⟩
    rw [← sub_sub]
    have e : ‖-2 * zeta ^ j‖ = 2 := by simp [norm_pow, norm_zeta]
    rw [← Complex.norm_conj (-2 * zeta ^ j), ← norm_mul] at hd
    obtain ⟨a, b, c⟩ := perturbed _ q hd hq
    rw [norm_mul, Complex.norm_conj] at c
    apply close hr hx ht
    · rw [norm_mul, e]; linarith
    · rw [norm_mul, e]; linarith
    · rw [norm_mul]
      simpa only [map_mul, mul_assoc] using c
  · refine ⟨ray 1, by simp [rim], ?_⟩
    have hs : ‖ray 1 - 2‖ ^ 2 = 4 * (φ - 2) ^ 2 := by
      have eq : ray 1 - 2 = 2 * zeta * (2 - (φ : ℂ)) := by
        rw [ray]
        linear_combination -2 * zeta * zeta_add_zeta_pow_four + 2 * zeta_pow_five
      rw [eq, norm_mul, norm_mul, norm_zeta, Complex.norm_ofNat, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hr' := Real.sqrt_le_iff.mp hr
    have : 2.14 < r := by nlinarith [hr'.1, hr'.2, phi_bounds.1]
    have h : ‖ray 1 - 2‖ < 0.8 := by nlinarith [phi_bounds.1, Real.goldenRatio_sq]
    rw [norm_sub_rev] at h
    linarith [norm_sub_le_norm_sub_add_norm_sub x 2 (ray 1)]

end TDCSG.Five.Hidden

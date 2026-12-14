/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusAngles
import TDCSG.Supercritical.DescentAngle

/-!
# Crossing from one disk to the other by powers of a turn

A nearest direction suffices to enter the opposite disk. For a point in
the outer annulus, the farther of two bracketing powers also keeps its
distance from the other centre above the inner radius.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Annulus

variable {n : ℕ} {s a K : ℝ} {b c x : ℂ}

private theorem quadratic_between {u v d p M : ℝ} (h₁ : u ≤ d) (h₂ : d ≤ v)
    (hu : u ^ 2 + 4 - 4 * u * p < M) (hv : v ^ 2 + 4 - 4 * v * p < M) :
    d ^ 2 + 4 - 4 * d * p < M := by
  rcases le_total (d + u) (4 * p) with h | h
  · nlinarith only [hu, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)]
  · nlinarith only [hv, mul_nonneg (sub_nonneg.mpr h₂)
      (show 0 ≤ d + v - 4 * p by linarith)]

/-- Even the endpoints of the closed radial interval can enter the other
open disk by a power of the first turn. -/
theorem Bounds.enter_of_le (h : Bounds n s a K) (hbc : ‖b - c‖ = 2)
    (hlo : a ≤ ‖x - c‖) (hhi : ‖x - c‖ ≤ s) :
    ∃ j : ℕ, ‖c + Letter.factor n .a ^ j * (x - c) - b‖ < s := by
  obtain ⟨j, hj⟩ := exists_nearest_power_cos h.hn (b - c) (x - c)
  rw [hbc] at hj
  refine ⟨j, (sq_lt_sq₀ (norm_nonneg _) (by linarith [h.hK, h.hKs] : 0 ≤ s)).mp ?_⟩
  rw [norm_sub_rev, ← sub_sub, Letter.factor]
  have hq := quadratic_between hlo hhi h.hinner (by linarith [h.hK, h.hKcos])
  linarith

theorem Bounds.enter (h : Bounds n s a K) (hbc : ‖b - c‖ = 2)
    (hlo : a < ‖x - c‖) (hhi : ‖x - c‖ < s) :
    ∃ j : ℕ, ‖c + Letter.factor n .a ^ j * (x - c) - b‖ < s :=
  h.enter_of_le hbc hlo.le hhi.le

private theorem far_power (hn : 7 ≤ n) (z : ℂ) :
    ∃ (j : ℕ) (δ : ℝ), π / n ≤ |δ| ∧ |δ| ≤ 2 * (π / n) ∧
      Letter.factor n .a ^ j * z = (‖z‖ : ℂ) * exp (δ * I) := by
  obtain ⟨j, δ, hδ, hδ', h₁, h₂⟩ := bracket hn z
  rcases le_total (π / n) δ with h | h
  · exact ⟨j, δ, by rwa [abs_of_nonneg hδ], by rwa [abs_of_nonneg hδ], h₁⟩
  · refine ⟨j + 1, δ - 2 * (π / n), ?_, ?_, h₂⟩ <;>
      rw [abs_of_nonpos (sub_nonpos.mpr hδ')] <;> linarith

private theorem dist_sq (hbc : ‖b - c‖ = 2) {j : ℕ} {δ : ℝ}
    (hj : Letter.factor n .a ^ j * ((x - c) * conj (b - c)) =
      (‖(x - c) * conj (b - c)‖ : ℂ) * exp (δ * I)) :
    ‖c + Letter.factor n .a ^ j * (x - c) - b‖ ^ 2 =
      ‖x - c‖ ^ 2 + 4 - 4 * ‖x - c‖ * Real.cos δ := by
  rw [show c + Letter.factor n .a ^ j * (x - c) - b =
      Letter.factor n .a ^ j * (x - c) - (b - c) by ring,
    ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq,
    norm_mul, norm_factor_pow, one_mul, hbc, mul_assoc, hj,
    norm_mul, norm_conj, hbc, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re]
  ring

/-- From the outer annulus a power sends the point strictly between the
inner and intermediate radii of the other centre. -/
theorem Bounds.outer_of_le (h : Bounds n s a K) (hbc : ‖b - c‖ = 2)
    (hlo : K ≤ ‖x - c‖) (hhi : ‖x - c‖ ≤ s) :
    ∃ j : ℕ, let y := c + Letter.factor n .a ^ j * (x - c)
      a < ‖y - b‖ ∧ ‖y - b‖ < K := by
  obtain ⟨j, δ, hδ, hδ', hj⟩ := far_power h.hn7 ((x - c) * conj (b - c))
  have hθ : 2 * (π / n) ≤ π := by linarith [(angle_bounds h.hn7).2, Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ hδ'
  have hc' := Real.cos_le_cos_of_nonneg_of_le_pi (angle_bounds h.hn7).1.le (hδ'.trans hθ) hδ
  rw [Real.cos_abs] at hc hc'
  have hd := norm_nonneg (x - c)
  refine ⟨j, ?_⟩
  dsimp only
  constructor
  · apply (sq_lt_sq₀ h.ha.le (norm_nonneg _)).mp
    rw [dist_sq hbc hj]
    have hs := (sq_lt_sq₀ h.ha.le (h.ha.trans h.hsin).le).mpr h.hsin
    nlinarith only [hs, Real.sin_sq_add_cos_sq (π / n),
      mul_le_mul_of_nonneg_left hc' hd, sq_nonneg (‖x - c‖ - 2 * Real.cos (π / n))]
  · apply (sq_lt_sq₀ (norm_nonneg _) (by linarith [h.hK] : 0 ≤ K)).mp
    rw [dist_sq hbc hj]
    have hq := quadratic_between (p := Real.cos (2 * (π / n))) (M := K ^ 2)
      hlo (hhi.trans h.hs) (by linarith [h.houter]) (by linarith [h.htwo])
    linarith [mul_le_mul_of_nonneg_left hc hd]

theorem Bounds.outer (h : Bounds n s a K) (hbc : ‖b - c‖ = 2)
    (hlo : K < ‖x - c‖) (hhi : ‖x - c‖ ≤ s) :
    ∃ j : ℕ, let y := c + Letter.factor n .a ^ j * (x - c)
      a < ‖y - b‖ ∧ ‖y - b‖ ≤ K := by
  obtain ⟨j, h₁, h₂⟩ := h.outer_of_le hbc hlo.le hhi
  exact ⟨j, h₁, h₂.le⟩

end TDCSG.Supercritical.Annulus

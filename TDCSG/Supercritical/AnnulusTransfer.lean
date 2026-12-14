/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusTurn

/-!
# Moving a line out of the central strip

A line passing near one disk centre can be rotated about that centre
to have intermediate offset from the other. The same power carries
a specified point of the line strictly into the opposite annulus.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Annulus

variable {n : ℕ} {s a K d δ : ℝ} {b c w : ℂ}

private theorem Bounds.choose_side (h : Bounds n s a K) (z : ℂ) (d : ℝ) :
    ∃ (j : ℕ) (δ : ℝ), |δ| ≤ 2 * (π / n) ∧ a < |d + 2 * Real.sin δ| ∧
      Letter.factor n .a ^ j * z = (‖z‖ : ℂ) * exp (δ * I) := by
  obtain ⟨j, δ, hδ, hδ', h₁, h₂⟩ := bracket h.hn7 z
  by_cases hs : a < |d + 2 * Real.sin δ|
  · exact ⟨j, δ, by rwa [abs_of_nonneg hδ], hs, h₁⟩
  refine ⟨j + 1, δ - 2 * (π / n), ?_, ?_, h₂⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hδ')]
    linarith
  · rw [← neg_sub (2 * (π / n)) δ, Real.sin_neg]
    exact lt_of_lt_of_le (by linarith [h.sin_gap hδ hδ', le_abs_self (d + 2 * Real.sin δ)])
      (neg_le_abs _)

private theorem Bounds.offset_upper (h : Bounds n s a K) (hd : |d| ≤ a)
    (hδ : |δ| ≤ 2 * (π / n)) :
    |d + 2 * Real.sin δ| ≤ a + 2 * Real.sin (2 * (π / n)) := by
  have ht : |δ| ≤ π := by linarith [(angle_bounds h.hn7).2, Real.pi_pos]
  refine le_trans (abs_add_le _ _) (add_le_add hd ?_)
  rw [abs_mul, abs_of_pos two_pos, Real.abs_sin_eq_sin_abs_of_abs_le_pi ht]
  exact mul_le_mul_of_nonneg_left (h.sin_mono (abs_nonneg _) hδ).2 two_pos.le

private theorem Bounds.along_upper (h : Bounds n s a K) (hδ : |δ| ≤ 2 * (π / n)) :
    |1.48 - 2 * Real.cos δ| ≤ 0.52 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show 2 * (π / n) ≤ π by linarith [(angle_bounds h.hn7).2, Real.pi_pos]) hδ
  rw [Real.cos_abs] at hc
  rw [abs_le]
  constructor <;> linarith [cos_double_lower h.hn7, Real.cos_le_one δ]

private theorem line_coordinates {u : ℂ} (hu : ‖u‖ = 1)
    (he : u * conj (b - c) = 2 * exp (δ * I)) (d : ℝ) :
    let y := c + u * ((1.48 : ℂ) + (d : ℂ) * I)
    ((y - b) * conj u).re = 1.48 - 2 * Real.cos δ ∧
    ((y - b) * conj u).im = d + 2 * Real.sin δ := by
  have h : (c + u * ((1.48 : ℂ) + (d : ℂ) * I) - b) * conj u =
      (1.48 + (d : ℂ) * I) - conj (u * conj (b - c)) := by
    have he' : u * conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one]
    rw [map_mul, conj_conj]
    linear_combination (1.48 + (d : ℂ) * I) * he'
  dsimp only
  rw [h, he]
  norm_num [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- A line of offset at most `a` from `c` is turned into one of offset
strictly between `a` and `K` from `b`. The sample at longitudinal
coordinate `1.48` lies strictly in the opposite annulus. -/
theorem Bounds.transfer_lt (h : Bounds n s a K) (hbc : ‖b - c‖ = 2)
    (hw : ‖w‖ = 1) (hd : |d| ≤ a) :
    ∃ j : ℕ, let u := Letter.factor n .a ^ j * w
      let y := c + u * ((1.48 : ℂ) + (d : ℂ) * I)
      a < ‖y - b‖ ∧ ‖y - b‖ < s ∧ a < |((y - b) * conj u).im| ∧
        |((y - b) * conj u).im| < K := by
  obtain ⟨j, δ, hδ, hlow, hj⟩ := h.choose_side (w * conj (b - c)) d
  let u := Letter.factor n .a ^ j * w
  let y := c + u * ((1.48 : ℂ) + (d : ℂ) * I)
  have hu : ‖u‖ = 1 := by rw [show u = Letter.factor n .a ^ j * w by rfl, norm_mul,
    norm_factor_pow, hw, one_mul]
  have he : u * conj (b - c) = 2 * exp (δ * I) := by
    unfold u
    rw [mul_assoc, hj, norm_mul, hw, norm_conj, hbc, one_mul, ofReal_ofNat]
  obtain ⟨hre, him⟩ := line_coordinates hu he d
  have hn : ‖(y - b) * conj u‖ = ‖y - b‖ := by rw [norm_mul, norm_conj, hu, mul_one]
  have hupp := h.offset_upper hd hδ
  refine ⟨j, ?_, ?_, by rwa [him], by rw [him]; exact hupp.trans_lt h.hoff⟩
  · exact lt_of_lt_of_le (by rwa [him]) ((abs_im_le_norm ((y - b) * conj u)).trans hn.le)
  · apply (sq_lt_sq₀ (norm_nonneg _) (by linarith [h.hK, h.hKs] : 0 ≤ s)).mp
    change ‖y - b‖ ^ 2 < _
    rw [← hn, ← normSq_eq_norm_sq, normSq_apply, hre, him]
    have h₁ := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 0.52)).mpr (h.along_upper hδ)
    have h₂ := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hupp)).mpr hupp
    rw [sq_abs] at h₁ h₂
    linarith only [h₁, h₂, h.hpoint]

theorem Bounds.transfer (h : Bounds n s a K) (hbc : ‖b - c‖ = 2)
    (hw : ‖w‖ = 1) (hd : |d| ≤ a) :
    ∃ j : ℕ, let u := Letter.factor n .a ^ j * w
      let y := c + u * ((1.48 : ℂ) + (d : ℂ) * I)
      a < ‖y - b‖ ∧ ‖y - b‖ < s ∧ a < |((y - b) * conj u).im| ∧
        |((y - b) * conj u).im| ≤ K := by
  obtain ⟨j, h₁, h₂, h₃, h₄⟩ := h.transfer_lt hbc hw hd
  exact ⟨j, h₁, h₂, h₃, h₄.le⟩

/-- A common choice of radii works at two for any two orders at least seven. -/
theorem exists_bounds_two {m : ℕ} (hm : 7 ≤ m) (hn : 7 ≤ n) :
    ∃ a : ℝ, Bounds m 2 a 1.78 ∧ Bounds n 2 a 1.78 := by
  have hs (j : ℕ) (hj : 7 ≤ j) : 0 < Real.sin (π / j) := by
    obtain ⟨h, h'⟩ := angle_bounds hj
    exact Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos])
  let a := min 0.01 (min (Real.sin (π / m)) (Real.sin (π / n)))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (hs m hm) (hs n hn))
  exact ⟨a, bounds_two hm ha (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)),
    bounds_two hn ha (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))⟩

end TDCSG.Supercritical.Annulus

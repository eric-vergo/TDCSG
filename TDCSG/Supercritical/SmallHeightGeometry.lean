/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.SmallHeightWeights
import TDCSG.Supercritical.HeightAngles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Norm bounds for small-order height escape -/

@[expose] public section

namespace TDCSG.Supercritical.Height.Small

open Complex
open scoped Real ComplexConjugate

variable {n : ℕ} {y : ℂ} {j p : ℤ} {δ : ℝ}

/-- The output of the chart switch in direction `j`. -/
noncomputable def step (n : ℕ) (j : ℤ) (y : ℂ) : ℂ := 2 * root n j - y

/-- The signed angular error for a direction at the input coordinate. -/
def Angle (n : ℕ) (j : ℤ) (y : ℂ) (δ : ℝ) : Prop :=
  root n j * conj y = (‖y‖ : ℂ) * exp (δ * I)

lemma nearest_direction (hn : 7 ≤ n) (y : ℂ) : ∃ (j : ℤ) (δ : ℝ),
    |δ| ≤ π / n ∧ Angle n j y δ := by
  obtain ⟨j, δ, hδ, h⟩ := nearest hn y 0
  exact ⟨j, δ, by simpa using hδ, by simpa [Angle, root] using h⟩

lemma norm_root (n : ℕ) (j : ℤ) : ‖root n j‖ = 1 := by
  rw [root, norm_zpow, Letter.factor, norm_exp_rotationAngle, one_zpow]

private lemma norm_step_sq [NeZero n] (h : Angle n j y δ) (p : ℤ) :
    ‖step n (j + p) y‖ ^ 2 = 4 + ‖y‖ ^ 2 - 4 * ‖y‖ * Real.cos (δ - p * (2 * (π / n))) := by
  simpa only [step, root_add] using step_sq (norm_root n j) h p

lemma error_upper (hδ : |δ| ≤ π / n) (hp : -1 ≤ p) (hp' : p ≤ 1) :
    |δ - p * (2 * (π / n))| ≤ 3 * (π / n) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hδ
  have hn : 0 ≤ π / n := by positivity
  interval_cases p <;> norm_num <;> apply abs_le.mpr <;> constructor <;> linarith

lemma error_lower (hδ : |δ| ≤ π / n) (h : π / 90 ≤ π / n)
    (hp : p = -1 ∨ p = 1) : π / 90 ≤ |δ - p * (2 * (π / n))| := by
  obtain ⟨hl, hh⟩ := abs_le.mp hδ
  rcases hp with rfl | rfl
  · norm_num
    exact le_trans (show π / 90 ≤ δ + 2 * (π / n) by linarith) (le_abs_self _)
  · norm_num
    exact le_trans (show π / 90 ≤ -(δ - 2 * (π / n)) by linarith) (neg_le_abs _)

/-- Every nearest triple is legal in the smaller annulus. -/
lemma inner_step [NeZero n] (hn : 9 ≤ n) (h : Angle n j y δ) (hδ : |δ| ≤ π / n)
    (hl : 0.05 ≤ ‖y‖) (hh : ‖y‖ ≤ 1.93) (hp : -1 ≤ p) (hp' : p ≤ 1) :
    0.05 ≤ ‖step n (j + p) y‖ ∧ ‖step n (j + p) y‖ ≤ 1.98 := by
  have hb : 3 * (π / n) ≤ π / 3 := by
    have he : π / (n : ℝ) ≤ π / 9 := div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by exact_mod_cast hn)
    linarith
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show π / 3 ≤ π by linarith [Real.pi_pos]) ((error_upper hδ hp hp').trans hb)
  rw [Real.cos_pi_div_three, Real.cos_abs] at hc
  constructor
  · have he := norm_sub_norm_le (2 * root n (j + p)) y
    rw [norm_mul, Complex.norm_two, norm_root, mul_one] at he
    unfold step
    linarith
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_step_sq h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh),
      mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hc)]

/-- A direction between two degrees and `3π/11` returns an outer coordinate
  to the smaller annulus. -/
lemma outer_step [NeZero n] (h : Angle n j y δ) (hl : 1.93 < ‖y‖) (hh : ‖y‖ ≤ 1.98)
    (ht : π / 90 ≤ |δ - p * (2 * (π / n))|) (ht' : |δ - p * (2 * (π / n))| ≤ 3 * π / 11) :
    0.05 ≤ ‖step n (j + p) y‖ ∧ ‖step n (j + p) y‖ ≤ 1.93 := by
  let t := δ - p * (2 * (π / n))
  have hsq := norm_step_sq h p
  have hd : 0.05 ≤ ‖y‖ := by linarith
  have ht'' : |t| ≤ 29 * π / 90 := ht'.trans (by linarith [Real.pi_pos])
  have hc : 0.6 ≤ Real.cos t := by
    have ha : |t| ≤ 0.86 := ht'.trans (by linarith [Real.pi_lt_d2])
    linarith [Real.one_sub_sq_div_two_le_cos (x := t),
      (sq_le_sq₀ (abs_nonneg t) (by norm_num)).mpr ha, sq_abs t]
  constructor
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [hsq]
    exact (step_bounds hd hh ht ht'').1
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [hsq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg y) hh 2,
      mul_le_mul hc hl.le (by norm_num) (by positivity)]

/-- The input is within `0.15` of the point twice its nearest unit direction
  when it has large norm and angular error at most two degrees. -/
lemma near_direction [NeZero n] (h : Angle n j y δ) (hl : 1.93 < ‖y‖) (hh : ‖y‖ ≤ 1.98)
    (hδ : |δ| ≤ π / 90) : ‖y - 2 * root n j‖ < 0.15 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  have he := norm_step_sq h 0
  norm_num [step] at he
  rw [norm_sub_rev, he]
  have ha : |δ| ≤ 0.035 := hδ.trans (by linarith [Real.pi_lt_d2])
  have hc : 1 - 0.035 ^ 2 / 2 ≤ Real.cos δ := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := δ),
      (sq_le_sq₀ (abs_nonneg δ) (by norm_num)).mpr ha, sq_abs δ]
  calc
    4 + ‖y‖ ^ 2 - 4 * ‖y‖ * Real.cos δ = (2 - ‖y‖) ^ 2 + 4 * ‖y‖ * (1 - Real.cos δ) := by ring
    _ ≤ 0.07 ^ 2 + 4 * 1.98 * (0.035 ^ 2 / 2) := by
      have hs := (sq_le_sq₀ (show 0 ≤ 2 - ‖y‖ by linarith) (by norm_num)).mpr
        (show 2 - ‖y‖ ≤ 0.07 by linarith)
      have hm := mul_le_mul hh (show 1 - Real.cos δ ≤ 0.035 ^ 2 / 2 by linarith)
        (sub_nonneg.mpr (Real.cos_le_one δ)) (by norm_num)
      linarith
    _ < 0.15 ^ 2 := by norm_num

end TDCSG.Supercritical.Height.Small

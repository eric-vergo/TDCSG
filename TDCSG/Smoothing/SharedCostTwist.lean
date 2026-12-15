/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TDCSG.Smoothing.Profiles

/-!
# Global shear bound for a squared-radius logistic twist

The logistic derivative multiplied by the absolute value of its argument is at most
one quarter. This controls the angular derivative multiplied by radius, uniformly
on the plane. Comparing rotations on the smaller vector then controls a whole run.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.SharedCost

noncomputable section

/-- Parameters of a signed squared-radius logistic turn. -/
structure Profile where
  s : ℝ
  n : ℕ
  R : ℝ
  h : ℝ
  hs : |s| = 1
  hn : 2 ≤ n
  hh : h ≠ 0

variable (a : Profile)

/-- Turn fraction as a function of the radius. -/
def Profile.turn := logisticTurns (· ^ 2) a.s a.n a.R a.h

/-- Global upper bound for the radial shear in radians. -/
def Profile.shear : ℝ := π / a.n * (a.R ^ 2 / |a.h| + 1)

theorem Profile.shear_pos : 0 < a.shear := by
  have hn : 0 < a.n := lt_of_lt_of_le (by decide : 0 < 2) a.hn
  unfold shear
  positivity

private theorem exp_tail (t : ℝ) :
    4 * |t| * Real.exp t ≤ (1 + Real.exp t) ^ 2 := by
  have ht := Real.self_le_sinh_iff.mpr (show 0 ≤ |t| / 2 by positivity)
  have h := Real.cosh_two_mul (|t| / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_abs, Real.cosh_eq,
    Real.exp_neg] at h
  have h' : 4 * |t| ≤ 2 + Real.exp t + (Real.exp t)⁻¹ := by
    nlinarith [Real.sinh_sq (|t| / 2), sq_nonneg (|t| - 2),
      pow_le_pow_left₀ (by positivity) ht 2]
  have he := Real.exp_pos t
  have hi := inv_mul_cancel₀ he.ne'
  nlinarith [mul_le_mul_of_nonneg_right h' he.le]

private theorem radial_tail (r : ℝ) :
    let t := (r ^ 2 - a.R ^ 2) / a.h
    4 * r ^ 2 * Real.exp t ≤ (a.R ^ 2 + |a.h|) * (1 + Real.exp t) ^ 2 := by
  intro t
  have hr : r ^ 2 ≤ a.R ^ 2 + |a.h| * |t| := by
    rw [← abs_mul, show a.h * t = r ^ 2 - a.R ^ 2 by
      exact mul_div_cancel₀ _ a.hh]
    linarith [le_abs_self (r ^ 2 - a.R ^ 2)]
  have he : 4 * Real.exp t ≤ (1 + Real.exp t) ^ 2 := by
    nlinarith [sq_nonneg (1 - Real.exp t)]
  linarith [mul_le_mul_of_nonneg_right hr (Real.exp_pos t).le,
    mul_le_mul_of_nonneg_left he (sq_nonneg a.R),
    mul_le_mul_of_nonneg_left (exp_tail t) (abs_nonneg a.h)]

private def rate (r : ℝ) : ℝ :=
  let e := Real.exp ((r ^ 2 - a.R ^ 2) / a.h)
  (-(a.s * (a.n * (e * (2 * r / a.h))))) / (a.n * (1 + e)) ^ 2

private theorem hasDeriv_turn (r : ℝ) : HasDerivAt a.turn (rate a r) r := by
  have hn : 0 < a.n := lt_of_lt_of_le (by decide : 0 < 2) a.hn
  have hd := (((((hasDerivAt_id' r).pow 2).sub_const (a.R ^ 2)).div_const a.h).exp.const_add
    1).const_mul (a.n : ℝ)
  have h := (hasDerivAt_const r a.s).div hd (by simp only [Pi.pow_apply]; positivity)
  simpa [rate, Profile.turn, logisticTurns, Pi.div_def] using! h

private theorem rate_le {r : ℝ} (hr : 0 ≤ r) :
    2 * π * |rate a r| * r ≤ a.shear := by
  have hn : 0 < a.n := lt_of_lt_of_le (by decide : 0 < 2) a.hn
  have hh := abs_pos.mpr a.hh
  simp only [rate, Profile.shear, abs_div, abs_neg, abs_mul, a.hs, abs_of_nonneg hr,
    Nat.abs_cast, Real.abs_exp, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos (show 0 < 1 + Real.exp ((r ^ 2 - a.R ^ 2) / a.h) by positivity),
    abs_pow]
  field_simp
  linarith [radial_tail a r]

/-- Weight the change of angle by the smaller of the two radii. -/
theorem Profile.turn_bound {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    2 * π * |a.turn v - a.turn u| * u ≤ a.shear * (v - u) := by
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have hc : Continuous a.turn := continuous_logisticTurns (continuous_id.pow 2)
    (show a.n ≠ 0 by have := a.hn; omega) _ _ _
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope a.turn (rate a) huv hc.continuousOn
    (fun r _ ↦ hasDeriv_turn a r)
  have ht : a.turn v - a.turn u = rate a r * (v - u) :=
    ((eq_div_iff (sub_pos.mpr huv).ne').mp he).symm
  rw [ht, abs_mul, abs_of_pos (sub_pos.mpr huv)]
  calc
    _ = (2 * π * |rate a r| * u) * (v - u) := by ring
    _ ≤ (2 * π * |rate a r| * r) * (v - u) := by gcongr; exact hr.1.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_le a (hu.trans hr.1.le)) (sub_nonneg.mpr huv.le)

private theorem phase_bound (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * π * |x - y| := by
  rw [show phase x - phase y = (phase (x - y) - 1) * phase y by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel], norm_mul, norm_phase, mul_one,
    phase, Circle.coe_exp, mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]

private theorem scaled_ordered (c : ℂ) (j : ℝ) {p q : ℂ} (h : ‖p - c‖ ≤ ‖q - c‖) :
    dist (twist c (fun r ↦ j * a.turn r) p) (twist c (fun r ↦ j * a.turn r) q) ≤
      (1 + |j| * a.shear) * dist p q := by
  let x := j * a.turn ‖p - c‖
  let y := j * a.turn ‖q - c‖
  have hd : ‖q - c‖ - ‖p - c‖ ≤ ‖p - q‖ := by
    simpa [norm_sub_rev q p] using norm_sub_norm_le (q - c) (p - c)
  rw [dist_eq_norm, dist_eq_norm, twist, twist, add_sub_add_left_eq_sub]
  change ‖phase x * (p - c) - phase y * (q - c)‖ ≤ _
  rw [show phase x * (p - c) - phase y * (q - c) =
    phase y * (p - q) + (phase x - phase y) * (p - c) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_phase, one_mul, norm_mul, norm_sub_rev (phase x), add_mul, one_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ 2 * π * |y - x| * ‖p - c‖ := by gcongr; exact phase_bound _ _
    _ = |j| * (2 * π * |a.turn ‖q - c‖ - a.turn ‖p - c‖| * ‖p - c‖) := by
      unfold x y
      rw [← mul_sub, abs_mul]
      ring
    _ ≤ |j| * (a.shear * (‖q - c‖ - ‖p - c‖)) := by
      exact mul_le_mul_of_nonneg_left (a.turn_bound (norm_nonneg _) h) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg _) a.shear_pos.le)

/-- A real multiplier covers forward runs and their inverses with the same constant. -/
theorem Profile.scaled_bound (c : ℂ) (j : ℝ) (p q : ℂ) :
    dist (twist c (fun r ↦ j * a.turn r) p) (twist c (fun r ↦ j * a.turn r) q) ≤
      (1 + |j| * a.shear) * dist p q := by
  rcases le_total ‖p - c‖ ‖q - c‖ with h | h
  · exact scaled_ordered a c j h
  · rw [dist_comm, dist_comm p q]
    exact scaled_ordered a c j h

/-- A run of one letter grows distances at most linearly in the number of twists. -/
theorem Profile.iterate_bound (c : ℂ) (j : ℕ) (p q : ℂ) :
    dist ((twist c a.turn)^[j] p) ((twist c a.turn)^[j] q) ≤
      (1 + j * a.shear) * dist p q := by
  simpa only [iterate_twist, twist, Nat.abs_cast] using a.scaled_bound c j p q

end

end TDCSG.Smoothing.SharedCost

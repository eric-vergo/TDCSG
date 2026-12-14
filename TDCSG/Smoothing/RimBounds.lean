/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform distortion bounds in scaled radial coordinates
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h x y u v d : ℝ}

private theorem radius_close (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3)
    (hu : |u| ≤ 3) (hd : |x - u| ≤ d) : |radius h x - radius h u| ≤ d / 196 := by
  have e : (radius h x - radius h u) * (radius h x + radius h u) = h * (x - u) := by
    linarith [radius_sq hh hs hx, radius_sq hh hs hu]
  have he := mul_le_mul hs hd (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos hh, ← abs_mul, ← e, abs_mul] at he
  have hl : 196 / 100 ≤ |radius h x + radius h u| :=
    le_trans (by linarith [(radius_bounds hh hs hx).1, (radius_bounds hh hs hu).1])
      (le_abs_self _)
  linarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (radius h x - radius h u))]

private theorem cosine_close (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3)
    (hu : |u| ≤ 3) (hv : |v| ≤ 3) (hd : |x - u| ≤ d) (hd' : |y - v| ≤ d) :
    |cosine h x y - cosine h u v| ≤ d / 72 := by
  have e : (cosine h x y - cosine h u v) * (2 * radius h x) =
      h * ((x - u) - (y - v)) - 2 * cosine h u v * (radius h x - radius h u) := by
    linarith [cosine_mul hh hs hx y, cosine_mul hh hs hu v]
  have ha : |h * ((x - u) - (y - v))| ≤ 1 / 100 * (d + d) := by
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul hs ((abs_sub _ _).trans (add_le_add hd hd')) (abs_nonneg _) (by norm_num)
  obtain ⟨hc, hc'⟩ := cosine_bounds hh hs hu hv
  have hb : |2 * cosine h u v * (radius h x - radius h u)| ≤ 2 * (3 / 5) * (d / 196) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * cosine h u v)]
    exact mul_le_mul (by linarith) (radius_close hh hs hx hu hd) (abs_nonneg _) (by norm_num)
  have hle := (abs_sub _ _).trans (add_le_add ha hb)
  rw [← e, abs_mul] at hle
  have hl : 196 / 100 ≤ |2 * radius h x| :=
    le_trans (by linarith [(radius_bounds hh hs hx).1]) (le_abs_self _)
  linarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (cosine h x y - cosine h u v)),
    (abs_nonneg _).trans hd]

private theorem acos_close (hx : x ∈ Icc (0 : ℝ) (3 / 5)) (hy : y ∈ Icc (0 : ℝ) (3 / 5)) :
    |Real.arccos x - Real.arccos y| ≤ 3 / 2 * |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (x - y)]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t ↦ -(1 / √(1 - t ^ 2))) ?_ ?_ (convex_Icc _ _) hy hx
  · rintro t ⟨ht, ht'⟩
    exact (Real.hasDerivAt_arccos (by linarith) (by linarith)).hasDerivWithinAt
  · rintro t ⟨ht, ht'⟩
    have hl : 2 / 3 ≤ √(1 - t ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ (by linarith : 0 < √(1 - t ^ 2))]
    linarith

theorem angle_close (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (hu : |u| ≤ 3) (hv : |v| ≤ 3) (hd : |x - u| ≤ d) (hd' : |y - v| ≤ d) :
    |angle h x y - angle h u v| ≤ d / 288 := by
  unfold angle
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * π),
    div_le_iff₀ (by positivity : 0 < 2 * π)]
  have ha := acos_close (cosine_bounds hh hs hx hy) (cosine_bounds hh hs hu hv)
  have hd0 := (abs_nonneg _).trans hd
  nlinarith [cosine_close hh hs hx hu hv hd hd', Real.pi_gt_three]

theorem angle_bounds (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hy : |y| ≤ 3) :
    1 / 8 < angle h x y ∧ angle h x y < 5 / 24 := by
  have e : angle h 0 0 = 1 / 6 := by
    simp only [angle, cosine, radius, sub_zero, mul_zero, add_zero, Real.sqrt_one, mul_one]
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp
    ring
  have he := angle_close hh hs hx hy (u := 0) (v := 0) (by norm_num) (by norm_num)
    (d := 3) (by simpa) (by simpa)
  rw [e, abs_le] at he
  constructor <;> linarith [he.1, he.2]

private theorem exp_three : 7 < Real.exp 3 ∧ Real.exp 3 < 23 := by
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  have hl := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : 3 ≠ 0)
  have hu := pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by decide : 3 ≠ 0)
  constructor <;> linarith

theorem turn_bounds (hx : |x| ≤ 3) : 1 / 12 < turn x ∧ turn x < 23 / 12 := by
  have hl := Real.exp_le_exp.mpr (abs_le.mp hx).1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)] at hl
  have hu := (Real.exp_le_exp.mpr (abs_le.mp hx).2).trans_lt exp_three.2
  unfold turn
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · linarith
  · nlinarith [exp_three.2, Real.exp_pos x]

/-- Inverse turn law on the range used by all the edges. -/
def inverse (t : ℝ) := Real.log ((2 - t) / t)

theorem inverse_turn (x : ℝ) : inverse (turn x) = x := by
  have e : (2 - turn x) / turn x = Real.exp x := by
    unfold turn
    field_simp
    ring
  rw [inverse, e, Real.log_exp]

theorem turn_inverse (hx : x ∈ Icc (1 / 4 : ℝ) (7 / 4)) : turn (inverse x) = x := by
  have hx' : 0 < x := by linarith [hx.1]
  have h : 0 < 2 - x := by linarith [hx.2]
  rw [turn, inverse, Real.exp_log (by positivity), div_eq_iff (by positivity)]
  field_simp
  ring

theorem inverse_mem (hx : x ∈ Icc (1 / 4 : ℝ) (7 / 4)) : |inverse x| ≤ 3 := by
  have hx' : 0 < x := by linarith [hx.1]
  have h : 0 < 2 - x := by linarith [hx.2]
  rw [abs_le, inverse, Real.le_log_iff_exp_le (by positivity),
    Real.log_le_iff_le_exp (by positivity), Real.exp_neg,
    inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ hx', div_le_iff₀ hx']
  constructor <;> nlinarith [exp_three.1, hx.1, hx.2]

private theorem log_sub_le (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) (hd : x - y ≤ d) (hd' : 0 ≤ d) :
    Real.log x - Real.log y ≤ 4 * d := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hq]
  nlinarith

theorem inverse_close (hx : x ∈ Icc (1 / 4 : ℝ) (7 / 4)) (hy : y ∈ Icc (1 / 4 : ℝ) (7 / 4)) :
    |inverse x - inverse y| ≤ 8 * |x - y| := by
  have h : 1 / 4 ≤ 2 - x := by linarith [hx.2]
  have k : 1 / 4 ≤ 2 - y := by linarith [hy.2]
  rw [inverse, inverse, Real.log_div (by linarith) (by linarith [hx.1]),
    Real.log_div (by linarith) (by linarith [hy.1]), abs_le]
  have hl := le_abs_self (x - y)
  have hu := neg_le_abs (x - y)
  have hd := abs_nonneg (x - y)
  constructor
  · linarith [log_sub_le hx.1 hy.1 hl hd, log_sub_le k h (by linarith) hd]
  · linarith [log_sub_le hy.1 hx.1 (by linarith) hd, log_sub_le h k (by linarith) hd]

end

end TDCSG.Smoothing.Horseshoe.Rim

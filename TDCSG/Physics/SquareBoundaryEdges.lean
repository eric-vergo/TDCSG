/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundarySine

/-!
# Edge contributions to even harmonics
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology AddCircle MeasureTheory
open scoped Real

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def shift (a : Angle) (f : C(Angle, ℂ)) : C(Angle, ℂ) :=
  ⟨fun x ↦ f (a + x), by fun_prop⟩

theorem mode_shift (n : ℕ) (a : Angle) (f : C(Angle, ℂ)) :
    mode n (shift a f) = ((a.toCircle : ℂ) ^ 2) ^ n * mode n f := by
  change (∫ x, wave n x * f (a + x) ∂haarAddCircle) = _ *
    ∫ x, wave n x * f x ∂haarAddCircle
  rw [← integral_add_left_eq_self (fun x ↦ wave n x * f x) a, ← integral_const_mul]
  have hu : ((a.toCircle : ℂ) ^ 2) ^ n * wave n a = 1 := by
    simp only [wave, ContinuousMap.coe_mk, ← mul_pow, Complex.mul_conj', norm_pow,
      Circle.norm_coe, one_pow, Complex.ofReal_one]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_add, ← mul_assoc, ← mul_assoc, hu, one_mul]

theorem mode_blade (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    mode n (blade w) = ↑‖w‖ * (w ^ 2 / ↑(‖w‖ ^ 2)) ^ n * mode n (blade 1) := by
  let u : Circle := ⟨w / ‖w‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)])⟩
  obtain ⟨a, ha⟩ := (homeomorphCircle (show 2 * π ≠ 0 by positivity)).surjective u
  rw [homeomorphCircle_apply] at ha
  have h : blade w = (‖w‖ : ℂ) • shift a (blade 1) := by
    have hu : (‖w‖ : ℂ) * (a.toCircle : ℂ) = w := by
      rw [ha]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
    ext x : 1
    simp only [blade, shift, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk,
      toCircle_add, Circle.coe_mul, one_mul]
    rw [← Complex.ofReal_mul, ← abs_of_nonneg (norm_nonneg w), ← abs_mul,
      ← Complex.im_ofReal_mul, ← mul_assoc, hu]
  rw [h, map_smul, mode_shift, ha, smul_eq_mul, mul_assoc, Complex.ofReal_pow, ← div_pow]

/-- The two nonvertical edge lengths are √464 and √296. -/
def edgeA : ℂ := ⟨8, 20⟩
def edgeB : ℂ := ⟨10, 14⟩

private theorem width (a b c x y : ℝ) :
    2 * (min (a * x) (b * x - c * |y|) + min (a * -x) (b * -x - c * |y|)) =
      -(2 * c * |y| + |c * y + (a - b) * x| + |c * y + (b - a) * x|) := by
  have hm (u v : ℝ) : 2 * min u v = u + v - |u - v| := by
    rcases le_total u v with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [mul_add, hm, hm]
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    ring_nf
  · rw [abs_of_nonpos h, show a * x - (b * x - c * -y) =
      -(c * y + (b - a) * x) by ring, show a * -x - (b * -x - c * -y) =
      -(c * y + (a - b) * x) by ring, abs_neg, abs_neg]
    ring

private theorem widths (z : ℂ) :
    2 * (support 0 z + support 1 z + (support 0 (-z) + support 1 (-z))) =
    -(36 * |z.im| + |(edgeA * z).im| + |(conj edgeA * z).im| +
      |(edgeB * z).im| + |(conj edgeB * z).im|) := by
  have ha := width 15 (-5) 8 z.re z.im
  have hb := width (-9) 5 10 z.re z.im
  norm_num [support, edgeA, edgeB, Complex.mul_im] at ha hb ⊢
  linarith

theorem mode_edges (n : ℕ) :
    4 * (mode n (face 0) + mode n (face 1)) =
      -(36 * mode n (blade 1) + mode n (blade edgeA) + mode n (blade (conj edgeA)) +
        mode n (blade edgeB) + mode n (blade (conj edgeB))) := by
  let F := face 0 + face 1
  have h : (2 : ℂ) • (F + shift (π : Angle) F) =
      -((36 : ℂ) • blade 1 + blade edgeA + blade (conj edgeA) +
        blade edgeB + blade (conj edgeB)) := by
    ext a : 1
    have hw := congrArg Complex.ofReal (widths a.toCircle)
    push_cast at hw
    simpa only [F, face, shift, blade, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.neg_apply, ContinuousMap.coe_mk, toCircle_add, Circle.coe_mul, angle_pi,
      neg_one_mul, smul_eq_mul, one_mul] using hw
  have he := congrArg (mode n) h
  simp only [F, map_smul, map_add, map_neg, mode_shift, angle_pi, neg_sq, one_pow, one_mul,
    smul_eq_mul] at he
  linear_combination he

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

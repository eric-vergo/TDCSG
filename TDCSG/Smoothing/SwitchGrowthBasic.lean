/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SharedCost
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Return word for two logistic rotations

At the common half-activation point, four turns about either center make a whole
revolution. The derivatives of the two returns are transverse shears.
-/

@[expose] public section

open scoped Real

namespace TDCSG.Smoothing.SwitchGrowth

open SharedCost (Profile)

noncomputable section

/-- Logistic parameters for this construction, with the specified sign. -/
def profile (s : ℝ) (hs : |s| = 1) : Profile :=
  ⟨s, 2, Real.sqrt (1 / 2), π, hs, by norm_num, Real.pi_ne_zero⟩

/-- Clockwise logistic letter about zero. -/
def left : Profile := profile (-1) (by norm_num)

/-- Counterclockwise logistic letter about one. -/
def right : Profile := profile 1 (by norm_num)

/-- The common half-activation point. Its two radial vectors are `p` and `p - 1`. -/
def p : ℂ := ⟨1 / 2, 1 / 2⟩

/-- First coordinate in the real basis `(p, p - 1)`. -/
def xCoord : ℂ →L[ℝ] ℝ := Complex.reCLM + Complex.imCLM

/-- Second coordinate in the real basis `(p, p - 1)`. -/
def yCoord : ℂ →L[ℝ] ℝ := Complex.imCLM - Complex.reCLM

/-- The derivative of the left return at `p`. -/
def leftShear : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ + xCoord.smulRight (p - 1)

/-- The derivative of the right return at `p`. -/
def rightShear : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ + yCoord.smulRight p

/-- The derivative of the whole block at `p`. -/
def derivative : ℂ →L[ℝ] ℂ := rightShear.comp leftShear

/-- Four left letters followed by four right letters. -/
def block : List Bool := List.replicate 4 false ++ List.replicate 4 true

/-- Repeat the eight-letter block `k` times. -/
def word : ℕ → List Bool
  | 0 => []
  | k + 1 => word k ++ block

/-- Action of the eight-letter block on the plane. -/
def step : ℂ → ℂ := forwardWord left.turn right.turn block

@[simp] theorem length_word (k : ℕ) : (word k).length = 8 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [word, block, ih, Nat.mul_succ]

theorem forwardWord_word (k : ℕ) (z : ℂ) :
    forwardWord left.turn right.turn (word k) z = step^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [word, forwardWord_append, ih, Function.iterate_succ_apply']; rfl

private theorem forwardWord_replicate (d : Bool) (j : ℕ) (z : ℂ) :
    forwardWord left.turn right.turn (List.replicate j d) z =
      (twist (if d then 1 else 0) (if d then right else left).turn)^[j] z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply]
    cases d <;> exact ih _

theorem step_apply (z : ℂ) :
    step z = (twist 1 right.turn)^[4] ((twist 0 left.turn)^[4] z) := by
  rw [step, block, forwardWord_append, forwardWord_replicate, forwardWord_replicate]
  rfl

private theorem profile_shear (s : ℝ) (hs : |s| = 1) :
    (profile s hs).shear = π / 2 + 1 / 4 := by
  simp only [profile, Profile.shear, Nat.cast_ofNat,
    Real.sq_sqrt (by norm_num : 0 ≤ (1 : ℝ) / 2), abs_of_pos Real.pi_pos]
  field_simp
  ring

/-- Each single-center word obeys the linear global bound for this pair. -/
theorem pure_bound (d : Bool) (j : ℕ) (z q : ℂ) :
    dist (forwardWord left.turn right.turn (List.replicate j d) z)
      (forwardWord left.turn right.turn (List.replicate j d) q) ≤
      (1 + j * (π / 2 + 1 / 4)) * dist z q := by
  rw [forwardWord_replicate, forwardWord_replicate]
  cases d
  · simpa only [Bool.false_eq_true, ↓reduceIte, left, profile_shear]
      using left.iterate_bound 0 j z q
  · simpa only [↓reduceIte, right, profile_shear] using right.iterate_bound 1 j z q

private def angle (s u : ℝ) : ℝ := 4 * π * s / (1 + Real.exp (u / π))

private theorem angle_zero (s : ℝ) : angle s 0 = 2 * π * s := by
  simp only [angle, zero_div, Real.exp_zero]
  ring

private theorem hasDerivAt_angle (s : ℝ) : HasDerivAt (angle s) (-s) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (4 * π * s)).div
    (((hasDerivAt_id' (0 : ℝ)).div_const π).exp.const_add 1) (by positivity)
  convert h using 1
  · rfl
  · norm_num
    field_simp

private def excess (c z : ℂ) : ℝ := Complex.normSq (z - c) - 1 / 2

private theorem excess_zero : excess 0 p = 0 := by
  norm_num [excess, p, Complex.normSq_apply]

private theorem excess_one : excess 1 p = 0 := by
  norm_num [excess, p, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private theorem hasFDerivAt_excess (c : ℂ) :
    HasFDerivAt (excess c)
      ((2 * (p - c).re) • Complex.reCLM + (2 * (p - c).im) • Complex.imCLM) p := by
  have hr := (Complex.reCLM.hasFDerivAt (x := p)).sub_const c.re
  have hi := (Complex.imCLM.hasFDerivAt (x := p)).sub_const c.im
  convert ((hr.pow 2).add (hi.pow 2)).sub_const (1 / 2 : ℝ) using 1
  · ext z
    simp [excess, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two]
  · ext z
    simp [Complex.sub_re, Complex.sub_im]

private theorem hasFDerivAt_excess_zero : HasFDerivAt (excess 0) xCoord p := by
  convert hasFDerivAt_excess 0 using 1
  ext z
  norm_num [p, xCoord]

private theorem hasFDerivAt_excess_one : HasFDerivAt (excess 1) yCoord p := by
  convert hasFDerivAt_excess 1 using 1
  ext z
  norm_num [p, yCoord, Complex.sub_re, Complex.sub_im]
  ring

private theorem iterate_profile (s : ℝ) (hs : |s| = 1) (c z : ℂ) :
    (twist c (profile s hs).turn)^[4] z =
      c + Complex.exp (↑(angle s (excess c z)) * Complex.I) * (z - c) := by
  rw [iterate_twist, phase, Circle.coe_exp]
  congr 4
  apply congrArg Complex.ofReal
  simp only [Profile.turn, profile, logisticTurns, Nat.cast_ofNat,
    Real.sq_sqrt (by norm_num : 0 ≤ (1 : ℝ) / 2), excess, Complex.normSq_eq_norm_sq, angle]
  field_simp

private theorem exp_angle_left : Complex.exp (↑(2 * π * (-1 : ℝ)) * Complex.I) = 1 := by
  push_cast
  rw [show 2 * (π : ℂ) * -1 * Complex.I = -(2 * (π : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private theorem exp_angle_right : Complex.exp (↑(2 * π * (1 : ℝ)) * Complex.I) = 1 := by
  simp [Complex.exp_two_pi_mul_I]

theorem left_return : (twist 0 left.turn)^[4] p = p := by
  rw [left, iterate_profile, excess_zero, angle_zero, exp_angle_left]
  simp

theorem right_return : (twist 1 right.turn)^[4] p = p := by
  simp only [right, iterate_profile, excess_one, angle_zero, exp_angle_right, one_mul,
    add_sub_cancel]

private theorem hasFDerivAt_iterate_profile (s : ℝ) (hs : |s| = 1) (c : ℂ)
    {A : ℂ →L[ℝ] ℝ} (hA : HasFDerivAt (excess c) A p) (hzero : excess c p = 0)
    (hexp : Complex.exp (↑(2 * π * s) * Complex.I) = 1) :
    HasFDerivAt ((twist c (profile s hs).turn)^[4])
      (ContinuousLinearMap.id ℝ ℂ + A.smulRight ((-s : ℝ) • (Complex.I * (p - c)))) p := by
  have ha : HasDerivAt (angle s) (-s) (excess c p) := hzero.symm ▸ hasDerivAt_angle s
  have hangle := ha.comp_hasFDerivAt p hA
  have harg := (Complex.ofRealCLM.hasFDerivAt.comp p hangle).mul_const Complex.I
  have he := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp p harg
  have hd := (he.mul ((hasFDerivAt_id p).sub_const c)).const_add c
  convert hd using 1
  · ext z
    simp [iterate_profile, Function.comp_def, Complex.ofRealCLM_apply]
  · ext z
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, hzero, angle_zero, hexp]
    simp [Complex.real_smul]
    ring

theorem hasFDerivAt_left : HasFDerivAt ((twist 0 left.turn)^[4]) leftShear p := by
  have he : (-(-1 : ℝ)) • (Complex.I * (p - 0)) = p - 1 := by
    apply Complex.ext <;>
      norm_num [p, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im]
  simpa only [he, left, leftShear] using
    hasFDerivAt_iterate_profile (-1) (by norm_num) 0 hasFDerivAt_excess_zero
      excess_zero exp_angle_left

theorem hasFDerivAt_right : HasFDerivAt ((twist 1 right.turn)^[4]) rightShear p := by
  have he : (-(1 : ℝ)) • (Complex.I * (p - 1)) = p := by
    apply Complex.ext <;>
      norm_num [p, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im]
  simpa only [he, right, rightShear] using
    hasFDerivAt_iterate_profile 1 (by norm_num) 1 hasFDerivAt_excess_one
      excess_one exp_angle_right

@[simp] theorem step_fix : step p = p := by
  rw [step_apply, left_return, right_return]

theorem hasFDerivAt_step : HasFDerivAt step derivative p := by
  have hr : HasFDerivAt _ rightShear ((twist 0 left.turn)^[4] p) :=
    left_return.symm ▸ hasFDerivAt_right
  rw [show step = (twist 1 right.turn)^[4] ∘ (twist 0 left.turn)^[4] from funext step_apply]
  exact hr.comp p hasFDerivAt_left

theorem derivative_coords (z : ℂ) :
    xCoord (derivative z) = 2 * xCoord z + yCoord z ∧
      yCoord (derivative z) = xCoord z + yCoord z := by
  constructor <;>
    simp [derivative, leftShear, rightShear, p, xCoord, yCoord, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

end

end TDCSG.Smoothing.SwitchGrowth

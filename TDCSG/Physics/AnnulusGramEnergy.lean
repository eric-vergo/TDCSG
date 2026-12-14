/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The two-circle inequality for odd holomorphic functions

Cauchy's theorem transports each Fourier coefficient between circles. Oddness eliminates
the constant term, so every remaining mode grows at least as fast in the two-circle
mean square as the modes of frequency one and minus one.
-/

@[expose] public section

noncomputable section

open AddCircle MeasureTheory Real Set

namespace TDCSG.Physics.AnnulusGram

/-- Symmetric open annulus in the covering coordinate. -/
def region (R : ℝ) : Set ℂ := {w | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}

variable {R r s : ℝ} {f : ℂ → ℂ}

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The angular variable in radians. -/
abbrev Angle := AddCircle (2 * π)

/-- The circle parametrized by the angular variable. -/
def point (r : ℝ) (t : Angle) : ℂ := r * (t.toCircle : ℂ)

theorem point_mem (hr : 0 < r) (hr' : r ∈ Ioo R⁻¹ R) (t : Angle) :
    point r t ∈ region R := by
  simpa [point, region, norm_mul, abs_of_pos hr] using hr'

private theorem point_coe (r t : ℝ) : point r t = circleMap 0 r t := by
  simp [point, toCircle_apply_mk, Circle.coe_exp, circleMap]

private theorem circle_coeff (hr : 0 < r) (n : ℤ) (f : ℂ → ℂ) :
    (∮ z in C(0, r), (z - 0)⁻¹ • (z ^ (-n) * f z)) =
      Complex.I * (r : ℂ) ^ (-n) * (2 * π : ℝ) * fourierCoeff (f ∘ point r) n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul]
  have hp : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [Complex.ofReal_div, Complex.ofReal_one, ← mul_assoc,
    mul_assoc _ _ (1 / _), mul_one_div_cancel hp, mul_one,
    ← intervalIntegral.integral_const_mul, circleIntegral]
  apply intervalIntegral.integral_congr
  intro t _
  have hn : point r t ≠ 0 := by simp [point, hr.ne']
  simp only [deriv_circleMap, sub_zero, ← point_coe, Function.comp_apply, smul_eq_mul,
    fourier_apply, toCircle_zsmul, Circle.coe_zpow]
  rw [mul_left_comm, mul_assoc (point r t), inv_mul_cancel_left₀ hn]
  rw [point, mul_zpow]
  ring

private theorem coeff_transport (hf : DifferentiableOn ℂ f (region R))
    (hr : 0 < r) (hrs : r ≤ s) (hl : R⁻¹ < r) (hu : s < R) (n : ℤ) :
    (s : ℂ) ^ (-n) * fourierCoeff (f ∘ point s) n =
      (r : ℂ) ^ (-n) * fourierCoeff (f ∘ point r) n := by
  have hd : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ s →
      DifferentiableAt ℂ (fun w ↦ w ^ (-n) * f w) z := by
    intro z hz hz'
    have ho : IsOpen (region R) := isOpen_lt continuous_const continuous_norm |>.inter
      (isOpen_lt continuous_norm continuous_const)
    exact (differentiableAt_id.zpow (.inl (norm_pos_iff.mp (hr.trans_le hz)))).mul
      (hf.differentiableAt (ho.mem_nhds ⟨hl.trans_le hz, hz'.trans_lt hu⟩))
  have he :=
    Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      (c := 0) (f := fun z ↦ z ^ (-n) * f z) hr hrs countable_empty
      (fun z hz ↦ by
        simp only [mem_sdiff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, not_lt] at hz
        exact (hd z hz.2 hz.1).continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        have h := hz.1
        simp only [mem_sdiff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, not_le] at h
        exact hd z h.2.le h.1.le)
  rw [circle_coeff (hr.trans_le hrs), circle_coeff hr] at he
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero
    (show ((2 * π : ℝ) : ℂ) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne'))
  convert he using 1 <;> ring

private theorem parseval {g : Angle → ℂ} (hg : Continuous g) :
    HasSum (fun n ↦ ‖fourierCoeff g n‖ ^ 2) (∫ t, ‖g t‖ ^ 2 ∂haarAddCircle) := by
  let G : C(Angle, ℂ) := ⟨g, hg⟩
  have h := hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 haarAddCircle ℂ G)
  simp_rw [fourierCoeff_toLp] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle G] with t ht
  exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht.symm

private theorem coeff_zero (hR : 1 < R) (hodd : ∀ w ∈ region R, f (-w) = -f w) :
    fourierCoeff (f ∘ point 1) 0 = 0 := by
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]
  apply integral_eq_zero_of_add_right_eq_neg (g := (π : Angle))
  intro t
  have hp : point 1 (t + π) = -point 1 t := by
    simp [point, toCircle_add, toCircle_apply_mk, Circle.coe_exp,
      Complex.exp_pi_mul_I]
  simp only [Function.comp_apply, hp]
  exact hodd _ (point_mem zero_lt_one ⟨inv_lt_one_of_one_lt₀ hR, hR⟩ t)

private theorem coeff_norm (hR : 1 < R) (hf : DifferentiableOn ℂ f (region R))
    (hr : 0 < r) (hr' : r ∈ Ioo R⁻¹ R) (n : ℤ) :
    ‖fourierCoeff (f ∘ point r) n‖ = r ^ n * ‖fourierCoeff (f ∘ point 1) n‖ := by
  have he : (r : ℂ) ^ (-n) * fourierCoeff (f ∘ point r) n =
      ((1 : ℝ) : ℂ) ^ (-n) * fourierCoeff (f ∘ point 1) n := by
    rcases le_total 1 r with h | h
    · exact coeff_transport hf zero_lt_one h (inv_lt_one_of_one_lt₀ hR) hr'.2 n
    · exact (coeff_transport hf hr h hr'.1 hR n).symm
  have he' := congrArg norm he
  rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    zpow_neg, Complex.ofReal_one, one_zpow, one_mul] at he'
  rw [← he', mul_inv_cancel_left₀ (by positivity : r ^ n ≠ 0)]

/-- The reciprocal pair sum increases away from the unit circle. -/
theorem growth_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ 2 + a⁻¹ ^ 2 ≤ b ^ 2 + b⁻¹ ^ 2 := by
  have hp : 0 < a := by linarith
  have hq := hp.trans_le hab
  have hf : 0 ≤ (b ^ 2 - a ^ 2) * ((a * b) ^ 2 - 1) := by
    have h₁ : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha (ha.trans hab)
    exact mul_nonneg (by nlinarith) (by nlinarith)
  field_simp
  linarith

private theorem mode_growth (hr : 1 < r) {n : ℤ} (hn : n ≠ 0) :
    r ^ 2 + r⁻¹ ^ 2 ≤ (r ^ n) ^ 2 + (r⁻¹ ^ n) ^ 2 := by
  rw [inv_zpow]
  rcases lt_or_gt_of_ne hn with h | h
  · have hy := growth_mono hr.le (show r ≤ r ^ (-n) by
      simpa using zpow_le_zpow_right₀ hr.le (show 1 ≤ -n by omega))
    rwa [zpow_neg, inv_inv, add_comm ((r ^ n)⁻¹ ^ 2)] at hy
  · exact growth_mono hr.le (by simpa using zpow_le_zpow_right₀ hr.le (show 1 ≤ n by omega))

/-- Angular mean square in normalized Haar measure. -/
def energy (f : ℂ → ℂ) (r : ℝ) : ℝ := ∫ t, ‖f (point r t)‖ ^ 2 ∂haarAddCircle

theorem continuous_slice (hf : DifferentiableOn ℂ f (region R))
    (hr : 0 < r) (hr' : r ∈ Ioo R⁻¹ R) : Continuous (f ∘ point r) :=
  hf.continuousOn.comp_continuous (continuous_const.mul
    (continuous_subtype_val.comp continuous_toCircle)) (point_mem hr hr')

/-- A sharp two-circle inequality for any odd scalar readout. -/
theorem odd_energy (hf : DifferentiableOn ℂ f (region R))
    (hodd : ∀ w ∈ region R, f (-w) = -f w) (hr : 1 < r) (hu : r < R) :
    (r ^ 2 + r⁻¹ ^ 2) * energy f 1 ≤ energy f r + energy f r⁻¹ := by
  have hp := zero_lt_one.trans hr
  have hR := hr.trans hu
  have hi : r⁻¹ ∈ Ioo R⁻¹ R :=
    ⟨(inv_lt_inv₀ (hp.trans hu) hp).mpr hu, (inv_lt_one_of_one_lt₀ hr).trans hR⟩
  have ho : r ∈ Ioo R⁻¹ R := ⟨(inv_lt_one_of_one_lt₀ hR).trans hr, hu⟩
  have hm : (1 : ℝ) ∈ Ioo R⁻¹ R := ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  refine hasSum_le ?_ ((parseval (continuous_slice hf zero_lt_one hm)).mul_left _)
    ((parseval (continuous_slice hf hp ho)).add
      (parseval (continuous_slice hf (inv_pos.mpr hp) hi)))
  intro n
  by_cases hn : n = 0
  · rw [hn, coeff_zero hR hodd, norm_zero]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · change _ ≤ _ + ‖fourierCoeff (f ∘ point r⁻¹) n‖ ^ 2
    rw [coeff_norm hR hf hp ho, coeff_norm hR hf (inv_pos.mpr hp) hi, mul_pow, mul_pow,
      ← add_mul]
    exact mul_le_mul_of_nonneg_right (mode_growth hr hn) (sq_nonneg _)

variable {ι : Type*} [Fintype ι] {g : ι → ℂ → ℂ} {a b : ℝ}

private theorem energy_bounds (hg : ∀ i, DifferentiableOn ℂ (g i) (region R))
    (hb : ∀ w ∈ region R, (∑ i, ‖g i w‖ ^ 2) ∈ Icc a b)
    (hr : 0 < r) (hr' : r ∈ Ioo R⁻¹ R) :
    (∑ i, energy (g i) r) ∈ Icc a b := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun t ↦ ‖g i (point r t)‖ ^ 2) haarAddCircle :=
    fun i _ ↦ ((continuous_slice (hg i) hr hr').norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold energy
  rw [← integral_finsetSum _ hi]
  constructor
  · simpa using integral_mono (integrable_const a) (integrable_finsetSum _ hi)
      (fun t ↦ (hb _ (point_mem hr hr' t)).1)
  · simpa using integral_mono (integrable_finsetSum _ hi) (integrable_const b)
      (fun t ↦ (hb _ (point_mem hr hr' t)).2)

/-- Uniform lower and upper bounds on the squared Euclidean norm of an odd holomorphic
vector obey this inequality. No boundary regularity is required. -/
theorem odd_bounds (hR : 1 < R) (hg : ∀ i, DifferentiableOn ℂ (g i) (region R))
    (hodd : ∀ i w, w ∈ region R → g i (-w) = -g i w)
    (hb : ∀ w ∈ region R, (∑ i, ‖g i w‖ ^ 2) ∈ Icc a b) :
    (R ^ 2 + R⁻¹ ^ 2) * a ≤ b + b := by
  have hp := zero_lt_one.trans hR
  have hc : ContinuousAt (fun r : ℝ ↦ (r ^ 2 + r⁻¹ ^ 2) * a) R := by fun_prop (disch := positivity)
  refine le_of_tendsto (hc.continuousWithinAt (s := Iio R)) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  have hrp := zero_lt_one.trans hr.1
  have hm := energy_bounds hg hb zero_lt_one ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  have ho := energy_bounds hg hb hrp ⟨(inv_lt_one_of_one_lt₀ hR).trans hr.1, hr.2⟩
  have hi := energy_bounds hg hb (inv_pos.mpr hrp)
    ⟨(inv_lt_inv₀ hp hrp).mpr hr.2, (inv_lt_one_of_one_lt₀ hr.1).trans hR⟩
  refine (mul_le_mul_of_nonneg_left hm.1 (by positivity : 0 ≤ r ^ 2 + r⁻¹ ^ 2)).trans ?_
  refine le_trans ?_ (add_le_add ho.2 hi.2)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ odd_energy (hg i) (hodd i) hr.1 hr.2

end TDCSG.Physics.AnnulusGram

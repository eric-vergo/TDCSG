/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealJetTransform

/-!
# Polynomial numerators on the positive ray

The positive power at the start of a period is kept in the scalar weight.
A zero of the numerator at one both improves the Mellin strip and saves a moment.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Topology

namespace TDCSG.Continuation.RealJet

variable {N d : ℕ} [NeZero N] {p : ℂ[X]} {σ : ℝ}

/-- Geometric series weight with the initial power of the variable included. -/
def weight (N : ℕ) (t : ℝ) : ℝ := Real.exp (-t) / (1 - Real.exp (-t) ^ N)

/-- The rational function along the real exponential ray. -/
def ray (N : ℕ) (p : ℂ[X]) (t : ℝ) : ℂ :=
  weight N t • p.eval (Real.exp (-t) : ℂ)

/-- The geometric denominator stays strictly positive at every positive input. -/
theorem denominator_pos (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-t) ^ N :=
  sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr ht)) (NeZero.ne _))

private theorem weight_pos {t : ℝ} (ht : 0 < t) : 0 < weight N t :=
  div_pos (Real.exp_pos _) (denominator_pos N ht)

private theorem ray_origin (N : ℕ) [NeZero N] :
    weight N =O[𝓝[>] 0] (· ^ (-(1 : ℝ))) := by
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' := mem_Ioi.mp ht
  rw [one_mul, Real.norm_of_nonneg (weight_pos ht').le, Real.rpow_neg_one,
    Real.norm_of_nonneg (inv_nonneg.mpr ht'.le), weight, ← one_div,
    div_le_div_iff₀ (denominator_pos N ht') ht', one_mul]
  have hq := pow_le_of_le_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr ht')).le (NeZero.ne N)
  have he : Real.exp (-t) * (t + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  linarith

private theorem bounded_polynomial (p : ℂ[X]) :
    (fun t : ℝ ↦ p.eval (Real.exp (-t) : ℂ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  ((p.continuous.comp (show Continuous (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) by
    fun_prop)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one _

/-- No cancellation at one is needed to the right of the pole. -/
theorem bounds (N : ℕ) [NeZero N] (p : ℂ[X]) : Bounds (ray N p) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht ↦ (denominator_pos N ht).ne')).smul
        (p.continuous.comp_continuousOn (by fun_prop))
  · have he := Real.tendsto_exp_neg_atTop_nhds_zero
    have hw : weight N =O[atTop] (fun t ↦ Real.exp (-t)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow N)
      have hi := (h.inv₀ (by simp [NeZero.ne N])).isBigO_one ℝ
      unfold weight
      simpa only [div_eq_mul_inv, mul_one] using (isBigO_refl _ _).mul hi
    have hp := p.continuous.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp he)
    unfold ray
    simpa only [Function.comp_def, smul_eq_mul, mul_one] using hw.smul (hp.isBigO_one ℝ)
  · unfold ray
    simpa only [smul_eq_mul, mul_one] using (ray_origin N).smul (bounded_polynomial p)

omit [NeZero N] in
private theorem cancel (r : ℂ[X]) (t : ℝ) :
    ray N ((X - C 1) * r) t =
      (weight N t * (1 - Real.exp (-t))) • (-r).eval (Real.exp (-t) : ℂ) := by
  simp only [ray, eval_mul, eval_sub, eval_X, eval_C, eval_neg, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- After cancellation the ray stays bounded at the origin. -/
theorem bounds_centered (N : ℕ) [NeZero N] (hp : p.eval 1 = 0) : Bounds (ray N p) 0 := by
  refine ⟨(bounds N p).continuous, (bounds N p).infinity, ?_⟩
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p 1 from hp)
  have hw : (fun t ↦ weight N t * (1 - Real.exp (-t))) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hq := Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (mem_Ioi.mp ht))
    rw [Real.norm_of_nonneg (mul_pos (weight_pos ht) (sub_pos.mpr hq)).le, norm_one,
      one_mul, weight, div_mul_eq_mul_div, div_le_one (denominator_pos N ht)]
    exact (mul_le_of_le_one_left (sub_pos.mpr hq).le hq.le).trans
      (sub_le_sub_left (pow_le_of_le_one (Real.exp_pos _).le hq.le (NeZero.ne _)) _)
  simp only [neg_zero, Real.rpow_zero]
  exact (hw.smul (bounded_polynomial (-r))).congr' (Eventually.of_forall fun t ↦
    (cancel r t).symm) (Eventually.of_forall fun _ ↦ one_smul _ _)

/-- The unmodified Mellin jet determines the polynomial above one. -/
theorem ray_unique (N : ℕ) [NeZero N] (hs : 1 < σ) (hd : p.natDegree < d)
    (hj : ∀ j < d, iteratedDeriv j (mellin (ray N p)) (σ : ℂ) = 0) : p = 0 :=
  (bounds N p).unique hs hd (fun _ ht ↦ ⟨_, weight_pos ht, rfl⟩) hj

/-- A forced root at one reduces the number of derivatives, also in the critical strip.
This includes the case of zero readings when the degree bound is zero. -/
theorem ray_unique_centered (N : ℕ) [NeZero N] (hs : 0 < σ) (hp : p.eval 1 = 0)
    (hd : p.natDegree ≤ d)
    (hj : ∀ j < d, iteratedDeriv j (mellin (ray N p)) (σ : ℂ) = 0) : p = 0 := by
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p 1 from hp)
  by_cases hr : r = 0
  · rw [hr, mul_zero]
  rw [natDegree_mul (X_sub_C_ne_zero _) hr, natDegree_X_sub_C] at hd
  have hzero : -r = 0 := (bounds_centered N hp).unique hs
    (by rw [natDegree_neg]; omega : (-r).natDegree < d)
    (fun t ht ↦ ⟨_, mul_pos (weight_pos ht)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr ht))), cancel r t⟩) hj
  exact (hr (neg_eq_zero.mp hzero)).elim

end TDCSG.Continuation.RealJet

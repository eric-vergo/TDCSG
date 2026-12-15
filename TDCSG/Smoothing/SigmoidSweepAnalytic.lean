/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SigmoidPolesRight

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Logistic readings along angular sweeps

A complex continuation of the angular readings separates their decay rates on
vertical rays. Opposite phases with zero offset have complementary readings.
-/

@[expose] public section

open Complex Filter Set
open scoped ComplexConjugate Real Topology

namespace TDCSG.Smoothing.SigmoidSweep

noncomputable section

variable {ι : Type*}

/-- A simultaneous left sweep with prescribed speeds, in radians. -/
def sweep (z : ι → ℂ) (v : ι → ℝ) (t : ℝ) (i : ι) : ℂ :=
  exp (((v i * t : ℝ) : ℂ) * I) * z i

/-- An antipodal pair at the radius where the two right sigmoid readings
sum to the multiplier divided by the order. -/
def centeredOpposite (R : ℝ) (z : ι → ℂ) (i j : ι) : Prop :=
  z j = -z i ∧ ‖z i‖ ^ 2 + 1 = R ^ 2

private def wave (v : ℝ) (p : ℂ) (t : ℂ) : ℂ :=
  exp (v * t * I) * p + exp (-(v * t * I)) * conj p

private def projection (v : ℝ) (p : ℂ) (t : ℝ) : ℝ :=
  (exp (((v * t : ℝ) : ℂ) * I) * p).re

private def denominator (A v : ℝ) (p : ℂ) (t : ℂ) : ℂ := 1 + exp (A - wave v p t)

private def reading (A v : ℝ) (p : ℂ) (t : ℝ) : ℝ :=
  (1 + Real.exp (A - 2 * projection v p t))⁻¹

private theorem wave_entire (v : ℝ) (p : ℂ) : AnalyticOnNhd ℂ (wave v p) univ := by
  intro t _
  have ht : AnalyticAt ℂ (fun t : ℂ ↦ v * t * I) t :=
    (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  exact (ht.cexp.mul analyticAt_const).add (ht.neg.cexp.mul analyticAt_const)

private theorem wave_ofReal (v : ℝ) (p : ℂ) (t : ℝ) :
    wave v p t = ((2 * projection v p t : ℝ) : ℂ) := by
  have h : conj (exp (((v * t : ℝ) : ℂ) * I) * p) =
      exp (-((v : ℂ) * t * I)) * conj p := by
    rw [map_mul, ← exp_conj, ofReal_mul, map_mul, map_mul, conj_ofReal, conj_ofReal,
      conj_I, mul_neg]
  rw [wave, ← h, ← ofReal_mul, projection, add_conj]

private theorem denom_ofReal (A v : ℝ) (p : ℂ) (t : ℝ) :
    denominator A v p t = ((1 + Real.exp (A - 2 * projection v p t) : ℝ) : ℂ) := by
  rw [denominator, wave_ofReal, ofReal_add, ofReal_one, ofReal_exp, ofReal_sub]

private theorem denom_entire (A v : ℝ) (p : ℂ) :
    AnalyticOnNhd ℂ (denominator A v p) univ := by
  intro t ht
  exact analyticAt_const.add ((analyticAt_const.sub (wave_entire v p t ht)).cexp)

private theorem continue_from_real {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hG : AnalyticOnNhd ℂ G univ) {x : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 x, F t = G t) (w : ℂ) :
    F w = G w := by
  have ht : Tendsto ofReal (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun he ↦ hy (ofReal_injective he)
  exact hF.eqOn_of_preconnected_of_frequently_eq hG isPreconnected_univ (mem_univ (x : ℂ))
    (ht.frequently ((h.filter_mono nhdsWithin_le_nhds).frequently)) (mem_univ w)

private theorem continued_relation (A v a : ι → ℝ) (p : ι → ℂ) (S : Finset ι)
    {c x : ℝ} (h : ∀ᶠ t in 𝓝 x, ∑ i ∈ S, a i * reading (A i) (v i) (p i) t = c)
    {w : ℂ} (hw : ∀ i ∈ S, denominator (A i) (v i) (p i) w ≠ 0) :
    ∑ i ∈ S, (a i : ℂ) * (denominator (A i) (v i) (p i) w)⁻¹ = c := by
  classical
  let D i := denominator (A i) (v i) (p i)
  have hp (T : Finset ι) : AnalyticOnNhd ℂ (fun t ↦ ∏ i ∈ T, D i t) univ :=
    T.analyticOnNhd_fun_prod fun i _ ↦ denom_entire _ _ _
  have hclear (t : ℂ) (ht : ∀ i ∈ S, D i t ≠ 0) :
      (∑ i ∈ S, (a i : ℂ) * (D i t)⁻¹) * ∏ j ∈ S, D j t =
        ∑ i ∈ S, (a i : ℂ) * ∏ j ∈ S.erase i, D j t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_prod_erase S (D · t) hi, mul_assoc, ← mul_assoc ((D i t)⁻¹),
      inv_mul_cancel₀ (ht i hi), one_mul]
  have he : ∑ i ∈ S, (a i : ℂ) * ∏ j ∈ S.erase i, D j w =
      c * ∏ j ∈ S, D j w := continue_from_real
    (S.analyticOnNhd_fun_sum fun i _ ↦ analyticOnNhd_const.mul (hp (S.erase i)))
    (analyticOnNhd_const.mul (hp S)) (x := x) ?_ w
  · rw [← hclear w hw] at he
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr hw) he
  filter_upwards [h] with t ht
  rw [← hclear t (fun i _ ↦ by simp only [D, denom_ofReal, ofReal_ne_zero]; positivity), ← ht,
    ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [D]
  rw [denom_ofReal, reading, ofReal_mul, ofReal_inv]

private theorem projection_ne_zero_dense {v : ℝ} {p : ℂ} (hv : v ≠ 0) (hp : p ≠ 0) :
    Dense {t | projection v p t ≠ 0} := by
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hx⟩ ↦ ?_
  by_contra! he
  have hw : ∀ t : ℂ, wave v p t = 0 := by
    apply continue_from_real (wave_entire v p) analyticOnNhd_const (x := x)
    filter_upwards [hU.mem_nhds hx] with t ht
    rw [wave_ofReal, show projection v p t = 0 from by
      by_contra hne
      exact (Set.eq_empty_iff_forall_notMem.mp he t) ⟨ht, hne⟩]
    simp
  have h₀ := hw ((0 : ℝ) : ℂ)
  rw [wave_ofReal, ofReal_eq_zero] at h₀
  have h₁ := hw ((π / 2 / v : ℝ) : ℂ)
  rw [wave_ofReal, ofReal_eq_zero, projection, show v * (π / 2 / v) = π / 2 by field_simp,
    ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I, mul_comm I, mul_I_re] at h₁
  simp only [projection, mul_zero, ofReal_zero, zero_mul, exp_zero, one_mul] at h₀
  exact hp (Complex.ext (by rw [zero_re]; linarith) (by rw [zero_im]; linarith))

private theorem projection_add (v : ℝ) (p q : ℂ) (t : ℝ) :
    projection v (p + q) t = projection v p t + projection v q t := by
  simp [projection, mul_add]

private theorem projection_sub (v : ℝ) (p q : ℂ) (t : ℝ) :
    projection v (p - q) t = projection v p t - projection v q t := by
  simp [projection, mul_sub]

private theorem projection_shift (v : ℝ) (p : ℂ) (x t : ℝ) :
    projection v p (x + t) = projection v (exp (((v * t : ℝ) : ℂ) * I) * p) x := by
  simp only [projection, mul_add, ofReal_add, add_mul, exp_add, mul_assoc]

private theorem projection_half_turn {v : ℝ} (hv : v ≠ 0) (p : ℂ) (x : ℝ) :
    projection v p (x + π / v) = -projection v p x := by
  rw [projection_shift, show v * (π / v) = π by field_simp, exp_pi_mul_I, neg_one_mul]
  simp [projection]

private theorem wave_re_vertical (v : ℝ) (p : ℂ) (x y : ℝ) :
    (wave v p ((x : ℂ) + y * I)).re =
      projection v p x * (Real.exp (v * y) + Real.exp (-(v * y))) := by
  have he : (v : ℂ) * ((x : ℂ) + y * I) * I = ((v * x : ℝ) : ℂ) * I - (v * y : ℝ) := by
    push_cast
    linear_combination (v : ℂ) * y * I_mul_I
  have hg : exp (-(((v * x : ℝ) : ℂ) * I)) * conj p =
      conj (exp (((v * x : ℝ) : ℂ) * I) * p) := by
    rw [map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  rw [wave, he, sub_eq_add_neg, neg_add, neg_neg, exp_add, exp_add, mul_right_comm _ _ p,
    mul_right_comm _ _ (conj p), hg, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp, add_re]
  rw [mul_re _ (↑(Real.exp (-(v * y))) : ℂ), mul_re _ (↑(Real.exp (v * y)) : ℂ)]
  simp only [ofReal_re, ofReal_im, mul_zero, sub_zero, conj_re, projection, mul_add]
  ring

private def rate (v y : ℝ) : ℝ := Real.exp (v * y) + Real.exp (-(v * y))

private theorem rate_grows {v : ℝ} (hv : 0 < v) : Tendsto (rate v) atTop atTop := by
  apply tendsto_atTop_mono (fun y ↦ le_add_of_nonneg_right (Real.exp_pos _).le)
  exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hv)

private theorem rate_gap {u v a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hlt : u < v ∨ u = v ∧ a < b) :
    Tendsto (fun y ↦ b * rate v y - a * rate u y) atTop atTop := by
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · have hv := hu.trans hlt
    apply tendsto_atTop_mono' atTop (f₁ := fun y ↦ b / 2 * Real.exp (v * y))
    · have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hlt))
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        he.eventually (eventually_ge_atTop (4 * a / b))] with y hy he
      change 4 * a / b ≤ Real.exp ((v - u) * y) at he
      have hd := (div_le_iff₀ hb).mp he
      have hm := mul_le_mul_of_nonneg_right hd (Real.exp_pos (u * y)).le
      rw [mul_right_comm (Real.exp _) b, ← Real.exp_add,
        show (v - u) * y + u * y = v * y by ring] at hm
      have hn : Real.exp (-(u * y)) ≤ Real.exp (u * y) :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg hu.le hy])
      have hp := mul_le_mul_of_nonneg_left hn ha.le
      unfold rate
      linarith [mul_nonneg hb.le (Real.exp_pos (-(v * y))).le]
    · exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hv)).const_mul_atTop
        (by positivity)
  · simpa only [sub_mul] using (rate_grows hu).const_mul_atTop (sub_pos.mpr hlt)

private def direction (c : ℝ) : ℝ := if 0 < c then 1 else -1

private theorem direction_mul (c : ℝ) : direction c * c = |c| := by
  rcases lt_or_ge 0 c with h | h <;> simp [direction, h, abs_of_pos, abs_of_nonpos]

private theorem direction_neg {c : ℝ} (hc : c ≠ 0) : direction (-c) = -direction c := by
  rcases lt_or_gt_of_ne hc with h | h
  · simp [direction, h.not_gt, neg_pos.mpr h]
  · simp [direction, h, (neg_lt_zero.mpr h).not_gt]

private def baseline (c : ℝ) : ℂ := if 0 < c then 1 else 0

private def decay (v : ℝ) (p : ℂ) (x y : ℝ) : ℂ :=
  exp (-(direction (projection v p x) : ℂ) * wave v p ((x : ℂ) + y * I))

private theorem decay_norm (v : ℝ) (p : ℂ) (x y : ℝ) :
    ‖decay v p x y‖ = Real.exp (-(|projection v p x| * rate v y)) := by
  rw [decay, norm_exp, ← ofReal_neg, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    wave_re_vertical, rate, neg_mul, ← mul_assoc, direction_mul]

private theorem decay_zero {v : ℝ} {p : ℂ} {x : ℝ} (hv : 0 < v)
    (hc : projection v p x ≠ 0) : Tendsto (decay v p x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [decay_norm]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((rate_grows hv).const_mul_atTop (abs_pos.mpr hc)))

private theorem decay_ratio_zero {u v : ℝ} {p q : ℂ} {x : ℝ} (hu : 0 < u)
    (hp : projection u p x ≠ 0) (hq : projection v q x ≠ 0)
    (hle : u < v ∨ u = v ∧ |projection u p x| < |projection v q x|) :
    Tendsto (fun y ↦ decay v q x y / decay u p x y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_div, decay_norm, ← Real.exp_sub]
  simpa only [Function.comp_def, neg_sub, neg_sub_neg] using Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (rate_gap hu (abs_pos.mpr hp) (abs_pos.mpr hq) hle))

private theorem reading_correction (A : ℝ) (W : ℂ) (c : ℝ)
    (h : 1 + exp ((direction c * A : ℝ) : ℂ) * exp (-(direction c : ℂ) * W) ≠ 0) :
    1 + exp (A - W) ≠ 0 ∧
    (1 + exp (A - W))⁻¹ - baseline c =
      -(direction c : ℂ) * exp ((direction c * A : ℝ) : ℂ) *
        (exp (-(direction c : ℂ) * W) /
          (1 + exp ((direction c * A : ℝ) : ℂ) * exp (-(direction c : ℂ) * W))) := by
  let e := exp (A - W)
  have hexp : exp (-(A : ℂ) + W) = e⁻¹ := by
    rw [show -(A : ℂ) + W = -((A : ℂ) - W) by ring, exp_neg]
  by_cases hc : 0 < c
  · have he : exp (A : ℂ) * exp (-W) = e := by rw [← exp_add, ← sub_eq_add_neg]
    simp only [direction, hc, ite_true, one_mul, ofReal_one, neg_one_mul, baseline] at h ⊢
    rw [he] at h
    refine ⟨h, ?_⟩
    rw [neg_mul, ← mul_div_assoc, he]
    change (1 + e)⁻¹ - 1 = -(e / (1 + e))
    field_simp
    ring
  · have he : exp (-(A : ℂ)) * exp W = e⁻¹ := by rw [← exp_add, hexp]
    simp only [direction, hc, ite_false, neg_one_mul, ofReal_neg, ofReal_one, neg_neg,
      one_mul, baseline, sub_zero] at h ⊢
    rw [he] at h
    have hD : 1 + e ≠ 0 := by
      intro hz
      apply h
      rw [eq_neg_of_add_eq_zero_right hz, inv_neg, inv_one, add_neg_cancel]
    refine ⟨hD, ?_⟩
    rw [← mul_div_assoc, he]
    have he₀ : e ≠ 0 := exp_ne_zero _
    change (1 + e)⁻¹ = e⁻¹ / (1 + e⁻¹)
    field_simp
    rw [add_comm e 1, div_self hD]

private theorem wave_neg (v : ℝ) (p t : ℂ) : wave v (-p) t = -wave v p t := by
  rw [wave, wave, map_neg, mul_neg, mul_neg, neg_add]

private theorem projection_neg (v : ℝ) (p : ℂ) (t : ℝ) :
    projection v (-p) t = -projection v p t := by simp [projection]

private theorem decay_neg {v : ℝ} {p : ℂ} {x : ℝ} (h : projection v p x ≠ 0) :
    decay v (-p) x = decay v p x := by
  ext y : 1
  simp [decay, projection_neg, direction_neg h, wave_neg]

private theorem dominant_relation (A v a : ι → ℝ) (p : ι → ℂ) (S : Finset ι)
    {x c q : ℝ} {i : ι} (hi : i ∈ S)
    (hv : ∀ j ∈ S, 0 < v j) (hq : ∀ j ∈ S, projection (v j) (p j) q ≠ 0)
    (h : ∀ᶠ t in 𝓝 x, ∑ j ∈ S, a j * reading (A j) (v j) (p j) t = c)
    (hcmp : ∀ j ∈ S, (v j = v i ∧ (p j = p i ∨ p j = -p i)) ∨
      v i < v j ∨ v i = v j ∧ |projection (v i) (p i) q| < |projection (v j) (p j) q|) :
    ∑ j ∈ S with v j = v i ∧ (p j = p i ∨ p j = -p i),
      a j * (-(direction (projection (v j) (p j) q)) *
        Real.exp (direction (projection (v j) (p j) q) * A j)) = 0 := by
  classical
  let P j := projection (v j) (p j) q
  let E j := decay (v j) (p j) q
  let d j := direction (P j)
  let B j : ℂ := exp ((d j * A j : ℝ) : ℂ)
  let f j : ℂ := (a j : ℂ) * (-(d j : ℂ) * B j)
  let F j y := 1 + B j * E j y
  let W (y : ℝ) : ℂ := (q : ℂ) + y * I
  let D j y := denominator (A j) (v j) (p j) (W y)
  have hE j (hj : j ∈ S) : Tendsto (E j) atTop (𝓝 0) := decay_zero (hv j hj) (hq j hj)
  have hF j (hj : j ∈ S) : Tendsto (F j) atTop (𝓝 1) := by
    simpa only [F, mul_zero, add_zero] using (hE j hj).const_mul (B j) |>.const_add 1
  have hC j (hj : j ∈ S) : ∀ᶠ y in atTop, D j y ≠ 0 ∧
      (D j y)⁻¹ - baseline (P j) = -(d j : ℂ) * B j * (E j y / F j y) := by
    filter_upwards [(hF j hj).eventually_ne one_ne_zero] with y hy
    exact reading_correction (A j) (wave (v j) (p j) (W y)) (P j) hy
  have hL j (hj : j ∈ S) : Tendsto (fun y ↦ (D j y)⁻¹) atTop (𝓝 (baseline (P j))) := by
    have ht := ((hE j hj).div (hF j hj) one_ne_zero).const_mul (-(d j : ℂ) * B j)
    have ht' : Tendsto (fun y ↦ -(d j : ℂ) * B j * (E j y / F j y) + baseline (P j))
        atTop (𝓝 (baseline (P j))) := by
      simpa only [Pi.div_apply, zero_div, mul_zero, zero_add] using ht.add_const (baseline (P j))
    exact ht'.congr' ((hC j hj).mono fun _ hy ↦ (sub_eq_iff_eq_add.mp hy.2).symm)
  have hsum : ∀ᶠ y in atTop, ∑ j ∈ S, (a j : ℂ) * (D j y)⁻¹ = c := by
    filter_upwards [(eventually_all_finset S).mpr hC] with y hy
    exact continued_relation A v a p S h (fun j hj ↦ (hy j hj).1)
  have hbase : ∑ j ∈ S, (a j : ℂ) * baseline (P j) = c :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun j hj ↦ (hL j hj).const_mul _)
      (tendsto_const_nhds.congr' (hsum.mono fun _ he ↦ he.symm))
  let T := S.filter fun j ↦ v j = v i ∧ (p j = p i ∨ p j = -p i)
  have hterm j (hj : j ∈ S) : Tendsto (fun y ↦ f j * ((E j y / E i y) / F j y))
      atTop (𝓝 (if j ∈ T then f j else 0)) := by
    by_cases ht : j ∈ T
    · have he : E j = E i := by
        obtain ⟨hvji, hpji⟩ := (Finset.mem_filter.mp ht).2
        rcases hpji with hpji | hpji
        · simp [E, hvji, hpji]
        · simpa [E, hvji, hpji] using decay_neg (hq i hi)
      have hne (y : ℝ) : E i y ≠ 0 := exp_ne_zero _
      have hone : Tendsto (fun _ : ℝ ↦ (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [he, div_self (hne _), ht, ite_true, div_one, mul_one, Pi.div_apply] using
        (hone.div (hF j hj) one_ne_zero).const_mul (f j)
    · have he := (hcmp j hj).resolve_left fun hji ↦ ht (Finset.mem_filter.mpr ⟨hj, hji⟩)
      have hr := decay_ratio_zero (hv i hi) (hq i hi) (hq j hj) he
      simpa only [E, ht, ite_false, zero_div, mul_zero, Pi.div_apply] using
        (hr.div (hF j hj) one_ne_zero).const_mul (f j)
  have hscaled : ∀ᶠ y in atTop, ∑ j ∈ S, f j * ((E j y / E i y) / F j y) = 0 := by
    filter_upwards [hsum, (eventually_all_finset S).mpr hC] with y hy hc
    have he : ∑ j ∈ S, f j * (E j y / F j y) = 0 := by
      calc
        _ = ∑ j ∈ S, ((a j : ℂ) * (D j y)⁻¹ - (a j : ℂ) * baseline (P j)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← mul_sub, (hc j hj).2]
          exact mul_assoc _ _ _
        _ = 0 := by rw [Finset.sum_sub_distrib, hbase, hy, sub_self]
    rw [← zero_div (E i y), ← he, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [div_eq_mul_inv]; ring
  have hzero := tendsto_nhds_unique (tendsto_finsetSum S hterm)
    (tendsto_const_nhds.congr' (hscaled.mono fun _ he ↦ he.symm))
  have hfilter : S.filter (· ∈ T) = T := by
    ext j
    simp [T]
  rw [← Finset.sum_filter, hfilter] at hzero
  exact ofReal_eq_zero.mp (by
    simpa only [T, f, d, P, B, ofReal_sum, ofReal_mul, ofReal_neg, ofReal_exp] using hzero)

private theorem exists_projection_angle (T : Finset (ℝ × ℂ)) :
    ∃ q : ℝ, ∀ vp ∈ T, vp.1 ≠ 0 → vp.2 ≠ 0 → projection vp.1 vp.2 q ≠ 0 := by
  let U (vp : ↥T) :=
    {q | vp.val.1 ≠ 0 → vp.val.2 ≠ 0 → projection vp.val.1 vp.val.2 q ≠ 0}
  have hopen (vp : ↥T) : IsOpen (U vp) := by
    by_cases hv : vp.val.1 = 0
    · simp [U, hv]
    by_cases hp : vp.val.2 = 0
    · simp [U, hp]
    simpa [U, hv, hp] using
      isOpen_ne_fun (f := projection vp.val.1 vp.val.2) (g := fun _ ↦ 0)
        (by unfold projection; fun_prop) continuous_const
  have hdense (vp : ↥T) : Dense (U vp) := by
    by_cases hv : vp.val.1 = 0
    · simp [U, hv]
    by_cases hp : vp.val.2 = 0
    · simp [U, hp]
    simpa [U, hv, hp] using projection_ne_zero_dense hv hp
  obtain ⟨q, hq⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  exact ⟨q, fun vp hmem ↦ mem_iInter.mp hq ⟨vp, hmem⟩⟩

private theorem exists_centered_pair (A v a : ι → ℝ) (p : ι → ℂ) {S : Finset ι}
    (hS : S.Nonempty) (hv : ∀ j ∈ S, 0 < v j) (hp : ∀ j ∈ S, p j ≠ 0)
    (ha : ∀ j ∈ S, a j ≠ 0)
    (hd : ∀ i ∈ S, ∀ j ∈ S, v i = v j → p i = p j → i = j)
    (hA : ∀ i ∈ S, ∀ j ∈ S, v i = v j → p j = -p i → A j = A i)
    {x c : ℝ} (h : ∀ᶠ t in 𝓝 x, ∑ j ∈ S, a j * reading (A j) (v j) (p j) t = c) :
    ∃ i ∈ S, ∃ j ∈ S, v j = v i ∧ p j = -p i ∧ A i = 0 ∧ a i = a j := by
  classical
  obtain ⟨k, hk, hkmin⟩ := S.exists_min_image v hS
  let M := S.filter fun j ↦ v j = v k
  have hkM : k ∈ M := Finset.mem_filter.mpr ⟨hk, rfl⟩
  let shift := π / v k
  let T := S.image (fun j ↦ (v j, p j)) ∪
    S.image (fun j ↦ (v j, exp (((v j * shift : ℝ) : ℂ) * I) * p j)) ∪
    (M ×ˢ M).image (fun jk ↦ (v k, p jk.1 + p jk.2)) ∪
    (M ×ˢ M).image (fun jk ↦ (v k, p jk.1 - p jk.2))
  obtain ⟨q, hq⟩ := exists_projection_angle T
  have hq₀ j (hj : j ∈ S) : projection (v j) (p j) q ≠ 0 :=
    hq (v j, p j) (by simp [T, Finset.mem_image_of_mem _ hj]) (hv j hj).ne' (hp j hj)
  have hq₁ j (hj : j ∈ S) : projection (v j) (p j) (q + shift) ≠ 0 := by
    rw [projection_shift]
    refine hq (v j, exp (((v j * shift : ℝ) : ℂ) * I) * p j) ?_ (hv j hj).ne'
      (mul_ne_zero (exp_ne_zero _) (hp j hj))
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hj)))
  obtain ⟨i, hi, hmin⟩ := M.exists_min_image (fun j ↦ |projection (v j) (p j) q|) ⟨k, hkM⟩
  obtain ⟨hiS, hiv⟩ := Finset.mem_filter.mp hi
  have hshift j (hj : v j = v k) : projection (v j) (p j) (q + shift) =
      -projection (v j) (p j) q := by
    rw [hj]
    exact projection_half_turn (hv k hk).ne' _ _
  have hcompare j (hj : j ∈ S) : (v j = v i ∧ (p j = p i ∨ p j = -p i)) ∨
      v i < v j ∨ v i = v j ∧ |projection (v i) (p i) q| < |projection (v j) (p j) q| := by
    by_cases hjv : v j = v k
    · have hjM : j ∈ M := Finset.mem_filter.mpr ⟨hj, hjv⟩
      rcases lt_or_eq_of_le (hmin j hjM) with hlt | he
      · exact .inr (.inr ⟨hiv.trans hjv.symm, hlt⟩)
      · refine .inl ⟨hjv.trans hiv.symm, ?_⟩
        rw [abs_eq_abs] at he
        rcases he with he | he
        · left
          by_contra hne
          have hz : projection (v k) (p j - p i) q ≠ 0 := hq (v k, p j - p i)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (show (j, i) ∈ M ×ˢ M from Finset.mem_product.mpr ⟨hjM, hi⟩)))
            (hv k hk).ne' (sub_ne_zero.mpr hne)
          simp only [hiv, hjv] at he
          exact hz (by rw [projection_sub, he, sub_self])
        · right
          by_contra hne
          have hn : p j + p i ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
          have hz : projection (v k) (p j + p i) q ≠ 0 := hq (v k, p j + p i)
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (show (j, i) ∈ M ×ˢ M from Finset.mem_product.mpr ⟨hjM, hi⟩))))
            (hv k hk).ne' hn
          simp only [hiv, hjv] at he
          exact hz (by rw [projection_add, he, add_neg_cancel])
    · exact .inr (.inl (hiv ▸ (hkmin j hj).lt_of_ne (fun he ↦ hjv he.symm)))
  have hcompare' j (hj : j ∈ S) : (v j = v i ∧ (p j = p i ∨ p j = -p i)) ∨
      v i < v j ∨ v i = v j ∧
        |projection (v i) (p i) (q + shift)| < |projection (v j) (p j) (q + shift)| := by
    rcases hcompare j hj with h | h | ⟨he, hlt⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨he, ?_⟩)
      simpa only [hshift i hiv, hshift j (he.symm.trans hiv), abs_neg] using hlt
  have eq₀ := dominant_relation A v a p S hiS hv hq₀ h hcompare
  have eq₁ := dominant_relation A v a p S hiS hv hq₁ h hcompare'
  let D := S.filter fun j ↦ v j = v i ∧ (p j = p i ∨ p j = -p i)
  change ∑ j ∈ D, _ = 0 at eq₀ eq₁
  by_cases hj : ∃ j ∈ S, v j = v i ∧ p j = -p i
  · obtain ⟨j, hjS, hjv, hjp⟩ := hj
    have hij : i ≠ j := by
      rintro rfl
      exact hp i hiS (self_eq_neg.mp hjp)
    have hD : D = {i, j} := by
      ext l
      simp only [D, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hlv, hlp | hlp⟩
        · exact .inl (hd l hl i hiS hlv hlp)
        · exact .inr (hd l hl j hjS (hlv.trans hjv.symm) (hlp.trans hjp.symm))
      · rintro (rfl | rfl)
        · exact ⟨hiS, rfl, .inl rfl⟩
        · exact ⟨hjS, hjv, .inr hjp⟩
    have hjA := hA i hiS j hjS hjv.symm hjp
    rw [hD, Finset.sum_pair hij] at eq₀ eq₁
    rw [hshift i hiv, hshift j (hjv.trans hiv)] at eq₁
    simp only [hjv, hjp, hjA, projection_neg, neg_neg] at eq₀ eq₁
    have he : a i * Real.exp (A i) = a j * Real.exp (-(A i)) ∧
        a i * Real.exp (-(A i)) = a j * Real.exp (A i) := by
      rcases lt_or_gt_of_ne (hq₀ i hiS) with hneg | hpos
      · simp only [direction, hneg.not_gt, neg_pos.mpr hneg, ite_false, ite_true, neg_neg,
          one_mul, neg_one_mul] at eq₀ eq₁
        exact ⟨by linarith [eq₁], by linarith [eq₀]⟩
      · simp only [direction, hpos, (neg_lt_zero.mpr hpos).not_gt, ite_false, ite_true, neg_neg,
          one_mul, neg_one_mul] at eq₀ eq₁
        exact ⟨by linarith [eq₀], by linarith [eq₁]⟩
    have haij : a i = a j := by
      apply mul_right_cancel₀ (ne_of_gt (add_pos (Real.exp_pos (A i)) (Real.exp_pos (-(A i)))))
      linear_combination he.1 + he.2
    have heA : Real.exp (A i) = Real.exp (-(A i)) :=
      mul_left_cancel₀ (ha i hiS) (he.1.trans (by rw [haij]))
    exact ⟨i, hiS, j, hjS, hjv, hjp, by linarith [Real.exp_injective heA], haij⟩
  · have hD : D = {i} := by
      ext l
      simp only [D, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hlv, hlp | hlp⟩
        · exact hd l hl i hiS hlv hlp
        · exact (hj ⟨l, hl, hlv, hlp⟩).elim
      · rintro rfl
        exact ⟨hiS, rfl, .inl rfl⟩
    rw [hD, Finset.sum_singleton] at eq₀
    exact (mul_ne_zero (ha i hiS) (mul_ne_zero (by simp [direction]; split <;> norm_num)
      (Real.exp_pos _).ne') eq₀).elim

private def normalizedPoint (v : ℝ) (p : ℂ) : ℂ := if 0 ≤ v then p else conj p

private theorem normalizedPoint_norm (v : ℝ) (p : ℂ) : ‖normalizedPoint v p‖ = ‖p‖ := by
  by_cases hv : 0 ≤ v <;> simp [normalizedPoint, hv]

private theorem normalizedPoint_eq_iff (v : ℝ) (p q : ℂ) :
    normalizedPoint v p = normalizedPoint v q ↔ p = q := by
  by_cases hv : 0 ≤ v
  · simp [normalizedPoint, hv]
  simpa only [normalizedPoint, hv, ite_false] using (starRingEnd ℂ).injective.eq_iff

private theorem normalizedPoint_neg (v : ℝ) (p : ℂ) :
    normalizedPoint v (-p) = -normalizedPoint v p := by
  by_cases hv : 0 ≤ v <;> simp [normalizedPoint, hv]

private theorem projection_normalized (v : ℝ) (p : ℂ) (t : ℝ) :
    projection |v| (normalizedPoint v p) t = projection v p t := by
  by_cases hv : 0 ≤ v
  · simp only [abs_of_nonneg hv, normalizedPoint, hv, ite_true]
  simp only [abs_of_nonpos (le_of_not_ge hv), normalizedPoint, hv, ite_false]
  rw [projection, projection]
  rw [neg_mul, ofReal_neg, neg_mul, ← conj_re (exp _ * p), map_mul, ← exp_conj,
    map_mul, conj_ofReal, conj_I, mul_neg]

local notation "G" => logisticTurns (· ^ 2)

private theorem logistic_eq_reading (s R : ℝ) (n : ℕ) (h : ℝ)
    (z : ι → ℂ) (v : ι → ℝ) (i : ι) (t : ℝ) :
    G s n R h ‖sweep z v t i - 1‖ = s / n *
      reading ((‖z i‖ ^ 2 + 1 - R ^ 2) / h) |v i| (normalizedPoint (v i) (z i / h)) t := by
  have hnorm : ‖sweep z v t i‖ = ‖z i‖ := by
    rw [sweep, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have he : (‖sweep z v t i - 1‖ ^ 2 - R ^ 2) / h =
      (‖z i‖ ^ 2 + 1 - R ^ 2) / h - 2 * projection (v i) (z i / h) t := by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_one, normSq_eq_norm_sq, hnorm, map_one,
      mul_one, projection, ← mul_div_assoc, div_ofReal_re, sweep]
    ring
  rw [logisticTurns, he, reading, projection_normalized, div_mul_eq_div_div, div_eq_mul_inv]

/-- A nonzero local constant relation among active readings contains a centered
antipodal pair with equal nonzero coefficients. The speeds may be arbitrary
nonzero reals, with equal speeds at equal starting radii. -/
theorem exists_centered_opposite_of_local {s R h : ℝ} {n : ℕ} (hs : s ≠ 0) (hn : n ≠ 0)
    (hh : h ≠ 0) {z : ι → ℂ} {v a : ι → ℝ} {S : Finset ι} (hd : InjOn z S)
    (hv : ∀ j ∈ S, z j ≠ 0 ∧ v j ≠ 0)
    (hequal : ∀ i ∈ S, ∀ j ∈ S, ‖z i‖ = ‖z j‖ → v i = v j)
    {x b : ℝ} (he : ∀ᶠ t in 𝓝 x, ∑ j ∈ S, a j * G s n R h ‖sweep z v t j - 1‖ = b)
    {k : ι} (hk : k ∈ S) (ha : a k ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, centeredOpposite R z i j ∧ a i = a j ∧ a i ≠ 0 := by
  classical
  let T := S.filter fun j ↦ a j ≠ 0
  let p j := normalizedPoint (v j) (z j / h)
  let A j := (‖z j‖ ^ 2 + 1 - R ^ 2) / h
  let d j := a j * (s / n)
  have hn₀ := div_ne_zero hs (Nat.cast_ne_zero.mpr hn)
  have hnorm (j : ι) : ‖p j‖ = ‖z j‖ / |h| := by
    dsimp only [p]
    rw [normalizedPoint_norm, norm_div, norm_real, Real.norm_eq_abs]
  have hv' (j) (hj : j ∈ T) := hv j (Finset.mem_filter.mp hj).1
  have hp j (hj : j ∈ T) : p j ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact div_ne_zero (norm_ne_zero_iff.mpr (hv' j hj).1) (abs_ne_zero.mpr hh)
  have hd' i (hi : i ∈ T) j (hj : j ∈ T) (he : ‖p i‖ = ‖p j‖) :
      ‖z i‖ = ‖z j‖ ∧ v i = v j := by
    rw [hnorm, hnorm] at he
    have he' := (div_left_inj₀ (abs_ne_zero.mpr hh)).mp he
    exact ⟨he', hequal i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 he'⟩
  have hop i (hi : i ∈ T) j (hj : j ∈ T) (he : p j = -p i) :
      z j = -z i ∧ A j = A i := by
    have ⟨hr, hs⟩ := hd' i hi j hj (by rw [he, norm_neg])
    have he' : normalizedPoint (v i) (z j / h) = normalizedPoint (v i) (-(z i / h)) := by
      dsimp only [p] at he
      simpa only [normalizedPoint_neg, ← hs] using he
    have he'' := (normalizedPoint_eq_iff _ _ _).mp he'
    rw [← neg_div] at he''
    exact ⟨(div_left_inj₀ (ofReal_ne_zero.mpr hh)).mp he'', by dsimp only [A]; rw [hr]⟩
  have hlocal : ∀ᶠ t in 𝓝 x, ∑ j ∈ T, d j * reading (A j) |v j| (p j) t = b := by
    filter_upwards [he] with t ht
    have hsum : ∑ j ∈ T, a j * G s n R h ‖sweep z v t j - 1‖ =
        ∑ j ∈ S, a j * G s n R h ‖sweep z v t j - 1‖ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' ↦ ?_
      have haz : a j = 0 := by by_contra hn; exact hj' (Finset.mem_filter.mpr ⟨hj, hn⟩)
      rw [haz, zero_mul]
    rw [← ht, ← hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [logistic_eq_reading s R n h, ← mul_assoc]
  have hdistinct i (hi : i ∈ T) j (hj : j ∈ T) (_ : |v i| = |v j|) (hpij : p i = p j) :
      i = j := by
    have he := (hd' i hi j hj (congrArg norm hpij)).2
    apply hd (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
    have hp' : normalizedPoint (v i) (z i / h) = normalizedPoint (v i) (z j / h) := by
      dsimp only [p] at hpij; rwa [← he] at hpij
    exact (div_left_inj₀ (ofReal_ne_zero.mpr hh)).mp ((normalizedPoint_eq_iff _ _ _).mp hp')
  obtain ⟨i, hi, j, hj, _, hpji, hA, hdij⟩ := exists_centered_pair A (fun j ↦ |v j|) d p
    (show T.Nonempty from ⟨k, Finset.mem_filter.mpr ⟨hk, ha⟩⟩)
    (fun j hj ↦ abs_pos.mpr (hv' j hj).2) hp
    (fun j hj ↦ mul_ne_zero (Finset.mem_filter.mp hj).2 hn₀) hdistinct
    (fun i hi j hj _ h ↦ (hop i hi j hj h).2) hlocal
  refine ⟨i, (Finset.mem_filter.mp hi).1, j, (Finset.mem_filter.mp hj).1,
    ⟨(hop i hi j hj hpji).1, ?_⟩, mul_right_cancel₀ hn₀ hdij, (Finset.mem_filter.mp hi).2⟩
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hA).resolve_right hh)

@[symm] theorem centeredOpposite_symm {R : ℝ} {z : ι → ℂ} {i j : ι}
    (h : centeredOpposite R z i j) : centeredOpposite R z j i := by
  exact ⟨by rw [h.1, neg_neg], by rw [h.1, norm_neg, h.2]⟩

private theorem sweep_complement (s h : ℝ) (n : ℕ) {R : ℝ} {z : ι → ℂ} {v : ι → ℝ}
    {i j : ι} (hop : centeredOpposite R z i j) (hv : v i = v j) (t : ℝ) :
    G s n R h ‖sweep z v t i - 1‖ + G s n R h ‖sweep z v t j - 1‖ = s / n := by
  have hj : sweep z v t j = -sweep z v t i := by simp only [sweep, ← hv, hop.1, mul_neg]
  rw [hj]
  exact SigmoidPoles.antipodal_sum s h n (by
    simpa only [sweep, norm_mul, norm_exp_ofReal_mul_I, one_mul] using hop.2)

/-- In a locally constant weighted sum, an active coordinate with no centered
antipodal partner in the sum has zero coefficient. -/
theorem coeff_eq_zero {s R h : ℝ} {n : ℕ} (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    {z : ι → ℂ} {v a : ι → ℝ} {S : Finset ι} (hd : InjOn z S)
    (hv : ∀ j ∈ S, z j ≠ 0 ∧ v j ≠ 0)
    (hequal : ∀ i ∈ S, ∀ j ∈ S, ‖z i‖ = ‖z j‖ → v i = v j)
    {x b : ℝ} (he : ∀ᶠ t in 𝓝 x, ∑ j ∈ S, a j * G s n R h ‖sweep z v t j - 1‖ = b)
    {k : ι} (hk : k ∈ S) (ho : ∀ j ∈ S, ¬centeredOpposite R z k j) : a k = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_contra ha
    obtain ⟨i, hi, j, hj, hop, heq, _⟩ :=
      exists_centered_opposite_of_local hs hn hh hd hv hequal he hk ha
    have hij : i ≠ j := by
      rintro rfl
      exact (hv i hi).1 (self_eq_neg.mp hop.1)
    have hki : k ≠ i := by rintro rfl; exact ho j hj hop
    have hkj : k ≠ j := by rintro rfl; exact ho i hi (centeredOpposite_symm hop)
    let T := (S.erase i).erase j
    have hT₁ : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hT₂ : T ⊂ S := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hi)
    have hlocal : ∀ᶠ t in 𝓝 x,
        ∑ l ∈ T, a l * G s n R h ‖sweep z v t l - 1‖ = b - a i * (s / n) := by
      filter_upwards [he] with t ht
      have hf := sweep_complement s h n hop
        (hequal i hi j hj (by rw [hop.1, norm_neg])) t
      dsimp only [T]
      rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        Finset.sum_erase_eq_sub hi, ht, ← heq]
      linear_combination -a i * hf
    exact ha (ih T hT₂ (hd.mono hT₁) (fun j hj ↦ hv j (hT₁ hj))
      (fun i hi j hj ↦ hequal i (hT₁ hi) j (hT₁ hj)) hlocal
      (by simp [T, hk, hki, hkj]) (fun j hj ↦ ho j (hT₁ hj)))

/-- A centered antipodal pair in a local constant relation has equal
coefficients, even with additional active coordinates at other radii. -/
theorem antipodal_coeff {s R h : ℝ} {n : ℕ} (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    {z : ι → ℂ} {v a : ι → ℝ} {S : Finset ι} (hd : InjOn z S)
    (hv : ∀ j ∈ S, z j ≠ 0 ∧ v j ≠ 0)
    (hequal : ∀ i ∈ S, ∀ j ∈ S, ‖z i‖ = ‖z j‖ → v i = v j)
    {x b : ℝ} (he : ∀ᶠ t in 𝓝 x, ∑ j ∈ S, a j * G s n R h ‖sweep z v t j - 1‖ = b)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hop : centeredOpposite R z i j) : a i = a j := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    exact (hv i hi).1 (self_eq_neg.mp hop.1)
  let T := S.erase j
  let d (l : ι) := a l - if l = i then a j else 0
  have hT : T ⊆ S := Finset.erase_subset _ _
  have hiT : i ∈ T := Finset.mem_erase.mpr ⟨hij, hi⟩
  have hd₀ : d i = 0 := by
    refine coeff_eq_zero (R := R) hs hn hh (hd.mono hT) (fun l hl ↦ hv l (hT hl))
      (fun i hi j hj ↦ hequal i (hT hi) j (hT hj)) (x := x) (b := b - a j * (s / n))
      ?_ hiT ?_
    · filter_upwards [he] with t ht
      have hf := sweep_complement s h n hop (hequal i hi j hj (by rw [hop.1, norm_neg])) t
      simp only [d, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        hiT, ite_true]
      dsimp only [T]
      rw [Finset.sum_erase_eq_sub hj, ht]
      linear_combination -a j * hf
    · intro l hl hpair
      exact (Finset.mem_erase.mp hl).1 (hd (hT hl) hj (hpair.1.trans hop.1.symm))
  simpa [d, sub_eq_zero] using hd₀

end

end TDCSG.Smoothing.SigmoidSweep

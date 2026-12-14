/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealJetPole

/-!
# Removing an unknown mean by dilation

The geometric kernel at twice the input has a compatible denominator. Subtracting
twice that kernel cancels its pole, with no loss of information in the polynomial.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped Topology

namespace TDCSG.Continuation.RealJet

open StrideMellin

variable {N : ℕ} [NeZero N] {p : ℂ[X]} {a b : ZMod N → ℂ} {s : ℂ} {σ : ℝ}

/-- After extracting one power of the variable, the period is doubled. -/
def dyadic (N : ℕ) (p : ℂ[X]) := (1 + X ^ N) * p - 2 * X * p.comp (X ^ 2)

omit [NeZero N] in
/-- Dilation forces a root at one independently of the original mean. -/
theorem dyadic_one (N : ℕ) (p : ℂ[X]) : (dyadic N p).eval 1 = 0 := by
  simp [dyadic, eval_comp]
  ring

omit [NeZero N] in
/-- Dilation doubles the degree budget before the root at one is removed. -/
theorem degree_dyadic (hd : p.natDegree < N) : (dyadic N p).natDegree ≤ 2 * N - 1 := by
  have h : (1 + (X : ℂ[X]) ^ N).natDegree ≤ N := by
    refine (natDegree_add_le _ _).trans ?_
    simp
  have h₂ : (2 * X : ℂ[X]).natDegree ≤ 1 := by
    simp
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
    (natDegree_mul_le.trans ?_))
  · omega
  · rw [natDegree_comp, natDegree_X_pow]
    omega

/-- The first nonzero term survives, even if the table begins with zeros. -/
theorem dyadic_injective_zero (h : dyadic N p = 0) : p = 0 := by
  by_contra hp
  obtain ⟨r, he, hr⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero, sub_zero] at he
  let k := p.rootMultiplicity 0
  have eq : (1 + X ^ N) * r = 2 * X * X ^ k * r.comp (X ^ 2) := by
    apply mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := ℂ)))
    have h' := sub_eq_zero.mp (show (1 + X ^ N) * p - 2 * X * p.comp (X ^ 2) = 0 from h)
    rw [he, mul_comp, pow_comp, X_comp, ← pow_mul, Nat.mul_comm 2, pow_mul,
      sq (X ^ p.rootMultiplicity 0)] at h'
    change (1 + X ^ N) * (X ^ k * r) = 2 * X * (X ^ k * X ^ k * r.comp (X ^ 2)) at h'
    linear_combination h'
  apply hr
  apply dvd_iff_isRoot.mpr
  simpa only [IsRoot, eval_mul, eval_add, eval_one, eval_pow, eval_X, zero_pow (NeZero.ne N),
    add_zero, one_mul, mul_zero, zero_mul] using congrArg (eval 0) eq

/-- The polynomial operation realizes the desired difference of two dilations. -/
theorem ray_dyadic (p : ℂ[X]) {t : ℝ} (ht : 0 < t) :
    ray (2 * N) (dyadic N p) t = ray N p t - (2 : ℂ) • ray N p (2 * t) := by
  let x : ℂ := Real.exp (-t)
  have h₁ : 1 - x ^ N ≠ 0 := by
    simpa only [x, ofReal_sub, ofReal_one, ofReal_pow] using
      (ofReal_ne_zero.mpr (denominator_pos N ht).ne')
  have h₂ : 1 - (x ^ 2) ^ N ≠ 0 := by
    rw [← pow_mul]
    simpa only [x, ofReal_sub, ofReal_one, ofReal_pow] using
      (ofReal_ne_zero.mpr (denominator_pos (2 * N) ht).ne')
  have hx : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, sq]
  simp only [ray, weight, real_smul, ofReal_div, ofReal_sub, ofReal_one, ofReal_pow,
    dyadic, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat,
    eval_comp, hx, smul_eq_mul, pow_mul]
  change x / (1 - (x ^ 2) ^ N) * ((1 + x ^ N) * p.eval x - 2 * x * p.eval (x ^ 2)) =
    x / (1 - x ^ N) * p.eval x - 2 * (x ^ 2 / (1 - (x ^ 2) ^ N) * p.eval (x ^ 2))
  field_simp
  rw [← pow_mul, mul_comm 2 N, pow_mul]
  ring

/-- The gamma factor multiplied by the dyadic pole cancellation factor. -/
def factor (s : ℂ) := Gamma s * (1 - 2 * (2 : ℂ) ^ (-s))

/-- The smoothed multiplier is holomorphic on the open right half-plane. -/
theorem factor_analytic (hs : 0 < s.re) : AnalyticAt ℂ factor s := by
  unfold factor
  simp_rw [cpow_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)]
  exact (gamma_analytic _ hs).fun_mul
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul
      (analyticAt_const.fun_mul analyticAt_id.neg).cexp))

private theorem right (a : ZMod N → ℂ) (hs : 1 < s.re) :
    mellin (ray (2 * N) (dyadic N (numerator a))) s = factor s * series a s := by
  have h := bounds N (numerator a)
  have hi := mellinConvergent_of_isBigO_rpow_exp zero_lt_one
    (h.continuous.locallyIntegrableOn measurableSet_Ioi) (by simpa using h.infinity)
    h.origin hs
  have he := (hasMellin_sub hi (((MellinConvergent.comp_mul_left
    (show (0 : ℝ) < 2 by norm_num)).mpr hi).const_smul (2 : ℂ))).2
  rw [mellin_const_smul, mellin_comp_mul_left _ _ (show (0 : ℝ) < 2 by norm_num),
    ray_mellin _ hs, ofReal_ofNat, smul_eq_mul, smul_eq_mul] at he
  refine Eq.trans ?_ (he.trans (by unfold factor; ring))
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg (_ • ·) (ray_dyadic _ ht)

/-- The smoothed Mellin transform represents the actual continued series in the strip.
Multiplying by the local coordinate first avoids any division at the pole. -/
theorem strip_mellin (a : ZMod N → ℂ) (hs : 0 < s.re) (hn : s ≠ 1) :
    mellin (ray (2 * N) (dyadic N (numerator a))) s = factor s * series a s := by
  let g := ray (2 * N) (dyadic N (numerator a))
  have hf : AnalyticOnNhd ℂ (fun z ↦ (z - 1) * mellin g z) {s | 0 < s.re} :=
    fun z hz ↦ (analyticAt_id.fun_sub analyticAt_const).fun_mul
      ((bounds_centered _ (dyadic_one _ _)).analytic z hz)
  have hg : AnalyticOnNhd ℂ (fun z ↦ factor z * regular a z) {s | 0 < s.re} :=
    fun z hz ↦ (factor_analytic hz).fun_mul (regular_analytic a z)
  have he := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
        (show 1 < (2 : ℂ).re by norm_num)] with z hz
      dsimp only [g]
      rw [right _ hz, regular_eq _ (by rintro rfl; simp at hz)]
      ring) hs
  dsimp only at he
  rw [regular_eq _ hn, mul_left_comm (factor s)] at he
  exact mul_left_cancel₀ (sub_ne_zero.mpr hn) he

/-- At a positive real centre away from one, at most `2 * N - 1` readings determine
an arbitrary complex periodic row, with no information about its mean. -/
theorem positive (hs : 0 < σ) (hn : σ ≠ 1)
    (hj : ∀ j < 2 * N - 1, iteratedDeriv j (series a) (σ : ℂ) =
      iteratedDeriv j (series b) (σ : ℂ)) : a = b := by
  have hn' := ofReal_ne_one.mpr hn
  apply sub_eq_zero.mp
  apply of_numerator_zero
  apply dyadic_injective_zero (N := N)
  refine ray_unique_centered (2 * N) hs (dyadic_one _ _) (degree_dyadic (degree_lt _))
    (jet_mul (factor_analytic hs) (series_analytic _ hn') ?_ (difference_jet hn' hj))
  filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
    (show 0 < (σ : ℂ).re from hs), isOpen_compl_singleton.eventually_mem hn'] with z hz hnz
  exact strip_mellin _ hz hnz

end TDCSG.Continuation.RealJet

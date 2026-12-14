/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# A polynomial sign test for logarithmic moments

Remove an arbitrary interior root by multiplying the density by a shifted logarithm.
Even multiplicities are harmless. Absolute integrability is required for every moment.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Topology

namespace TDCSG.Continuation.RealJet

/-- Vanishing Lebesgue moments on the positive ray, including their integrability. -/
def Vanishes (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j < d, IntegrableOn (fun t ↦ Real.log t ^ j * f t) (Ioi 0) ∧
    (∫ t in Ioi 0, Real.log t ^ j * f t) = 0

variable {d : ℕ} {f : ℝ → ℝ} {p : ℝ[X]}

private theorem Vanishes.shift (h : Vanishes (d + 1) f) (z : ℝ) :
    Vanishes d (fun t ↦ (Real.log z - Real.log t) * f t) := by
  intro j hj
  obtain ⟨hi, he⟩ := h j (by omega)
  obtain ⟨hi', he'⟩ := h (j + 1) (by omega)
  have eq : (fun t ↦ Real.log t ^ j * ((Real.log z - Real.log t) * f t)) =
      fun t ↦ Real.log z * (Real.log t ^ j * f t) - Real.log t ^ (j + 1) * f t :=
    funext fun t ↦ by ring
  rw [eq]
  exact ⟨(hi.const_mul _).sub hi', by
    rw [integral_sub (hi.const_mul _) hi', integral_const_mul, he, he', mul_zero, sub_zero]⟩

private theorem negative (hc : ContinuousOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (he : (∫ t in Ioi 0, f t) = 0) {y : ℝ} (hy : 0 < y) (hne : f y ≠ 0) :
    ∃ x ∈ Ioi 0, f x < 0 := by
  by_contra! h
  have ha : 0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioi h
  exact hne (Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae ha hi).mp he) isOpen_Ioi hc continuousOn_const hy)

private theorem root (hc : ContinuousOn f (Ioi 0))
    (hs : ∀ t, 0 < t → 0 ≤ f t * p.eval (Real.exp (-t)))
    (h : Vanishes (d + 1) f) {y : ℝ} (hy : 0 < y) (hne : f y ≠ 0) :
    ∃ z ∈ Ioi (0 : ℝ), p.eval (Real.exp (-z)) = 0 := by
  obtain ⟨hi, he⟩ : IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = 0 := by
    simpa using h 0 (by omega)
  obtain ⟨u, hu, h₁⟩ := negative hc hi he hy hne
  obtain ⟨v, hv, h₂⟩ := negative hc.neg hi.neg
    (by simp only [Pi.neg_apply, integral_neg, he, neg_zero])
    hy (neg_ne_zero.mpr hne)
  have hp := p.continuous.comp (show Continuous (fun t : ℝ ↦ Real.exp (-t)) by fun_prop)
  refine isPreconnected_Ioi.intermediate_value hu hv hp.continuousOn
    (show (0 : ℝ) ∈ _ from ⟨?_, ?_⟩)
  · exact nonpos_of_mul_nonneg_right (hs u hu) h₁
  · exact nonneg_of_mul_nonneg_right (hs v hv) (neg_neg_iff_pos.mp h₂)

/-- A degree below the number of moments cannot certify a strict sign match anywhere
on the ray. Only weak sign agreement is needed away from the witness. -/
theorem sign_test (hc : ContinuousOn f (Ioi 0)) (hd : p.natDegree < d)
    (hs : ∀ t, 0 < t → 0 ≤ f t * p.eval (Real.exp (-t))) (h : Vanishes d f)
    (y : ℝ) (hy : 0 < y) : f y * p.eval (Real.exp (-y)) = 0 := by
  induction d generalizing f p with
  | zero => omega
  | succ d ih =>
    by_contra hn
    obtain ⟨z, hz, he⟩ := root hc hs h hy (left_ne_zero_of_mul hn)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p (Real.exp (-z)) from he)
    have hq : q ≠ 0 := by rintro rfl; simp at hn
    rw [natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hd
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_left_comm (f _)] at hn hs
    have hg : ContinuousOn (fun t ↦ (Real.log z - Real.log t) * f t) (Ioi 0) :=
      (continuousOn_const.sub (Real.continuousOn_log.mono
        (fun t ht ↦ (mem_Ioi.mp ht).ne'))).mul hc
    have hz' : 0 < z := hz
    have hsg (t : ℝ) (ht : 0 < t) :
        0 ≤ (Real.log z - Real.log t) * f t * q.eval (Real.exp (-t)) := by
      rw [mul_assoc]
      rcases lt_trichotomy t z with htz | rfl | hzt
      · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log ht htz.le))
          (nonneg_of_mul_nonneg_right (hs t ht)
            (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg htz))))
      · simp
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.log_le_log hz' hzt.le))
          (nonpos_of_mul_nonneg_right (hs t ht)
            (sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hzt))))
    have hzero := ih hg (by omega) hsg (h.shift z)
    rw [mul_assoc] at hzero
    rcases mul_eq_zero.mp hzero with hlog | heq
    · have := Real.log_injOn_pos hz' hy (sub_eq_zero.mp hlog)
      subst z
      simp at hn
    · exact hn (by rw [heq, mul_zero])

/-- Every complex derivative of a Mellin transform in an open strip is an absolutely
convergent logarithmic moment. -/
theorem mellin_moment {s : ℂ} {g : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn g (Ioi 0))
    (ht : g =O[atTop] (· ^ (-a))) (ha : s.re < a)
    (hz : g =O[𝓝[>] 0] (· ^ (-b))) (hb : b < s.re) (j : ℕ) :
    HasMellin (fun t ↦ Real.log t ^ j • g t) s (iteratedDeriv j (mellin g) s) := by
  induction j generalizing g a b with
  | zero =>
    simpa using (show HasMellin g s (mellin g s) from
      ⟨mellinConvergent_of_isBigO_rpow (hc.locallyIntegrableOn measurableSet_Ioi)
        ht ha hz hb, rfl⟩)
  | succ j ih =>
    let k (t : ℝ) := Real.log t • g t
    have he : deriv (mellin g) =ᶠ[𝓝 s] mellin k := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).eventually_mem ha,
        (isOpen_lt continuous_const Complex.continuous_re).eventually_mem hb] with z h₁ h₂
      exact (mellin_hasDerivAt_of_isBigO_rpow (hc.locallyIntegrableOn measurableSet_Ioi)
        ht h₁ hz h₂).2.deriv
    obtain ⟨x, hx, hx'⟩ := exists_between ha
    obtain ⟨y, hy, hy'⟩ := exists_between hb
    have hk : ContinuousOn k (Ioi 0) := (Real.continuousOn_log.mono
      (fun t ht ↦ (mem_Ioi.mp ht).ne')).smul hc
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq]
    simpa only [k, pow_succ, mul_smul] using ih hk
      (isBigO_rpow_top_log_smul hx' ht) hx (isBigO_rpow_zero_log_smul hy hz) hy'

end TDCSG.Continuation.RealJet

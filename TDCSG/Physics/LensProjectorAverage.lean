/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SectorBoundSupport
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Small area averages detect a signed density -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace TDCSG.Physics.LensProjector

section Average

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ℂ → F}

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem small_shift (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball (0 : ℂ) δ, (∫ y, ‖f (y - x) - f y‖) < ε := by
  let g : ℂ → C(ℂ, ℂ) := fun x ↦ ⟨fun y ↦ y - x, continuous_id.sub continuous_const⟩
  have hg : Continuous g := by
    let u : C(ℂ × ℂ, ℂ) := ⟨fun p ↦ p.2 - p.1, continuous_snd.sub continuous_fst⟩
    exact u.curry.continuous
  have hm (x : ℂ) : MeasurePreserving (g x) volume volume := measurePreserving_sub_right _ x
  let u := hf.toL1 f
  let v := fun x ↦ Lp.compMeasurePreserving (g x) (hm x) u
  have hc : Continuous v :=
    (continuous_const (y := u)).compMeasurePreservingLp hg hm (by simp)
  have he (x : ℂ) : ⇑(v x) =ᵐ[volume] fun y ↦ f (y - x) :=
    (Lp.coeFn_compMeasurePreserving u (hm x)).trans
      ((hm x).quasiMeasurePreserving.ae hf.coeFn_toL1)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hb := h hx
  rw [dist_eq_norm, L1.norm_eq_integral_norm] at hb
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hb
  filter_upwards [Lp.coeFn_sub (v x) (v 0), he x, he 0] with y hy hx h₀
  simp only [hy, Pi.sub_apply, hx, h₀, sub_zero]

omit [CompleteSpace F] in
private theorem shift_integrable (hf : Integrable f volume) {A : Set ℂ}
    (hA : volume A < ⊤) :
    Integrable (fun p : ℂ × ℂ ↦ f (p.1 - p.2)) (volume.prod (volume.restrict A)) := by
  have h : Integrable (fun _ ↦ (1 : ℝ)) (volume.restrict A) := integrableOn_const hA.ne
  simpa using h.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- The error of the unnormalized average is bounded by the area times
any prescribed tolerance, independently of the shape of the averaging set. -/
theorem average_error (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Set ℂ, MeasurableSet A → A ⊆ ball 0 δ →
      (∫ y, ‖(∫ x in A, f (y - x)) - volume.real A • f y‖) ≤ volume.real A * ε := by
  obtain ⟨δ, hδ, h⟩ := small_shift hf hε
  refine ⟨δ, hδ, fun A hA hs ↦ ?_⟩
  have hm : volume A < ⊤ := (measure_mono hs).trans_lt measure_ball_lt_top
  have h₁ : Integrable (fun _ ↦ (1 : ℝ)) (volume.restrict A) := integrableOn_const hm.ne
  have h₂ : Integrable (fun p : ℂ × ℂ ↦ f p.1) (volume.prod (volume.restrict A)) := by
    simpa [Function.comp_def] using (h₁.smul_prod hf).swap
  have hi := ((shift_integrable hf hm).sub h₂).norm
  calc
    _ ≤ ∫ y, ∫ x in A, ‖f (y - x) - f y‖ := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi.integral_prod_left
        (.of_forall fun y ↦ ?_)
      change ‖_ - _‖ ≤ ∫ x in A, ‖f (y - x) - f y‖
      rw [← setIntegral_const, ← integral_sub (hf.comp_sub_left y).integrableOn
        (integrableOn_const hm.ne)]
      exact norm_integral_le_integral_norm _
    _ = ∫ x in A, ∫ y, ‖f (y - x) - f y‖ := integral_integral_swap hi
    _ ≤ ∫ _ in A, ε := setIntegral_mono_on hi.integral_prod_right
        (integrableOn_const hm.ne) hA fun x hx ↦ (h x (hs hx)).le
    _ = _ := setIntegral_const _

/-- In particular, convolution with a small set loses arbitrarily little
of the integral of the norm, after normalization by its area. -/
theorem average_lower (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Set ℂ, MeasurableSet A → A ⊆ ball 0 δ →
      volume.real A * ((∫ y, ‖f y‖) - ε) ≤ ∫ y, ‖∫ x in A, f (y - x)‖ := by
  obtain ⟨δ, hδ, h⟩ := average_error hf hε
  refine ⟨δ, hδ, fun A hA hs ↦ ?_⟩
  have hi := (shift_integrable hf ((measure_mono hs).trans_lt
    measure_ball_lt_top)).integral_prod_left
  have hj : Integrable (fun y ↦ volume.real A • f y) volume := hf.smul (volume.real A)
  have he : (∫ y, ‖volume.real A • f y‖ - ‖∫ x in A, f (y - x)‖) ≤ volume.real A * ε := by
    refine (integral_mono (hj.norm.sub hi.norm) (hi.sub hj).norm fun y ↦ ?_).trans (h A hA hs)
    exact (norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
  rw [integral_sub hj.norm hi.norm] at he
  simp_rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg, integral_const_mul] at he
  linarith

end Average

/-- If a real density is positive on a set of positive area, every sufficiently
small positive-area averaging set has a translate with positive integral. -/
theorem positive_average {f : ℂ → ℝ} (hf : Integrable f volume) (hp : ¬ f ≤ᵐ[volume] 0) :
    ∃ δ > 0, ∀ A : Set ℂ, MeasurableSet A → A ⊆ ball 0 δ → 0 < volume A →
      ∃ y, 0 < ∫ x in A, f (y - x) := by
  have ht : 0 < (∫ y, ‖f y‖) + ∫ y, f y := by
    rw [← integral_add hf.norm hf]
    have hn (y : ℂ) : 0 ≤ ‖f y‖ + f y := by linarith [neg_le_abs (f y), Real.norm_eq_abs (f y)]
    refine lt_of_le_of_ne (integral_nonneg hn) fun he ↦ hp ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall hn)
      (hf.norm.add hf)).mp he.symm] with y hy
    change ‖f y‖ + f y = 0 at hy
    exact le_of_add_le_of_nonneg_right hy.le (norm_nonneg (f y))
  obtain ⟨δ, hδ, h⟩ := average_lower hf (half_pos ht)
  refine ⟨δ, hδ, fun A hA hs hpos ↦ ?_⟩
  have hm : volume A < ⊤ := (measure_mono hs).trans_lt measure_ball_lt_top
  have ha : 0 < volume.real A := ENNReal.toReal_pos hpos.ne' hm.ne
  have hmass : (∫ y, ∫ x in A, f (y - x)) = volume.real A * ∫ y, f y := by
    rw [integral_integral_swap (f := fun y x ↦ f (y - x)) (shift_integrable hf hm)]
    simp_rw [integral_sub_right_eq_self f, setIntegral_const, smul_eq_mul]
  by_contra! hn
  have hw := h A hA hs
  simp_rw [Real.norm_eq_abs, fun y ↦ abs_of_nonpos (hn y), integral_neg, hmass] at hw
  simp_rw [Real.norm_eq_abs] at ht
  nlinarith [mul_pos ha ht]

end TDCSG.Physics.LensProjector

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TrigDistributionCircle
public import TDCSG.Continuation.TrigDistributionPrune
import Mathlib.MeasureTheory.Integral.Average

/-!
# Distribution of the small values of exponential sums

Among the points of a positive-measure sublevel, one can choose a point
where the logarithmic error is no larger than the number of elimination steps.
This gives the constant `3 * exp 1` for full circles and hence for arbitrary
distinct real frequencies.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace TDCSG.Continuation.TrigDistribution

open Polynomial Real

private theorem select_point {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioc 0 (2 * π))
    (hpos : 0 < volume.real s) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 (2 * π)))
    (hg₀ : ∀ᵐ t ∂volume.restrict (Ioc 0 (2 * π)), 0 ≤ g t)
    {B : ℝ} (hgi : (∫ t in Ioc 0 (2 * π), g t) ≤ B * volume.real s)
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume.restrict (Ioc 0 (2 * π)), P t) :
    ∃ t ∈ s, P t ∧ g t ≤ B := by
  have hfin := measure_ne_top_of_subset hsub (measure_Ioc_lt_top (μ := volume)).ne
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hfin
  have hne : volume.restrict s ≠ 0 := by
    intro he
    apply (measureReal_ne_zero_iff hfin).mp hpos.ne'
    rw [← Measure.restrict_apply_univ, he]
    rfl
  have hp := (ae_restrict_mem hs).and (ae_restrict_of_ae_restrict_of_subset hsub hP)
  obtain ⟨t, ht, ht'⟩ := exists_notMem_null_le_average hne (hg.mono_set hsub) (ae_iff.mp hp)
  obtain ⟨hts, hPt⟩ := not_not.mp ht
  refine ⟨t, hts, hPt, ht'.trans ?_⟩
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_comm]
  exact (setIntegral_mono_set hg hg₀ (Eventually.of_forall hsub)).trans hgi

/-- The full-circle distribution estimate for polynomials with at least two terms. -/
theorem circle_estimate : CircleEstimate (3 * exp 1) := by
  intro p hp u hu j
  let n := p.support.card - 1
  let E := {t ∈ Ioc 0 (2 * π) | ‖p.eval (circleMap 0 1 t)‖ < u}
  let δ := volume.real E / (2 * π)
  change δ ^ n * ‖p.coeff j‖ ≤ (3 * exp 1) ^ n * u
  by_cases hj : j ∈ p.support
  case neg =>
    have he : p.coeff j = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hj)
    rw [he, norm_zero, mul_zero]
    positivity
  have hs : E ⊆ Ioc 0 (2 * π) := fun _ ht ↦ ht.1
  have hm : MeasurableSet E := measurableSet_Ioc.inter
    (isOpen_lt (p.continuous.comp (continuous_circleMap 0 1)).norm continuous_const).measurableSet
  rcases measureReal_nonneg (μ := volume) (s := E) |>.eq_or_lt with hzero | hpos
  · have hn : n ≠ 0 := by unfold n; omega
    rw [show δ = 0 by simp [δ, ← hzero], zero_pow hn, zero_mul]
    positivity
  have hδ : 0 < δ := div_pos hpos (by positivity)
  have hle : δ ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * π)).mpr
    refine (measureReal_mono hs measure_Ioc_lt_top.ne).trans ?_
    rw [volume_real_Ioc, sub_zero, max_eq_left (by positivity)]
  obtain ⟨g, hg, hg₀, hgi, hgv⟩ := coefficient_majorant p j hj δ hδ hle
  have hE : 2 * π * δ = volume.real E := by
    unfold δ
    field_simp
  rw [hE] at hgi
  obtain ⟨t, ht, hv, ht'⟩ := select_point hm hs hpos hg hg₀ hgi hgv
  have he : exp (g t) ≤ exp 1 ^ n := by
    rw [← exp_nat_mul, mul_one]
    exact exp_le_exp.mpr ht'
  refine hv.trans ?_
  calc
    _ ≤ 3 ^ n * u * exp 1 ^ n := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2.le (by positivity)) he
        (exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The limiting distribution bound for every sum with at least two distinct frequencies. -/
theorem distribution : Distribution (3 * exp 1) := circle_estimate.distribution

end TDCSG.Continuation.TrigDistribution

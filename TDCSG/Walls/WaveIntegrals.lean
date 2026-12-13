/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PlaneWave
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Integrals of plane wave sums

The Riemann–Lebesgue lemma gives the vanishing average for a finite sum of
nonzero frequencies. Distinct frequencies leave only the diagonal terms in
the limiting integral of the squared norm.
-/

@[expose] public section

open Complex Filter MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform Real RealInnerProductSpace Topology

namespace TDCSG.Five

private theorem tendsto_setIntegral_planeWave {a : ℂ} {k : ℕ → ℝ} {D : Set ℂ}
    (hD : MeasurableSet D) (hk : Tendsto k atTop atTop) (ha : a ≠ 0) :
    Tendsto (fun n => ∫ z in D, planeWave (k n * a) z) atTop (𝓝 0) := by
  have hfreq : Tendsto (fun n => -(k n • conj a)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_neg, norm_smul, Complex.norm_conj, Function.comp_apply] using
      (tendsto_norm_atTop_atTop.comp hk).atTop_mul_const (norm_pos_iff.mpr ha)
  convert (tendsto_integral_exp_inner_smul_cocompact
    (D.indicator fun _ : ℂ => (1 : ℂ))).comp hfreq using 1
  funext n
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ D
  · have hinner : ⟪z, conj a⟫ = (a * z).re := by
      rw [real_inner_comm, Complex.inner, Complex.conj_conj, mul_comm]
    have hmul : (((k n : ℂ) * a) * z).re = k n * (a * z).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    simp only [Set.indicator_of_mem hz, Circle.smul_def, smul_eq_mul, mul_one,
      Real.fourierChar_apply, inner_neg_right, neg_neg, real_inner_smul_right, hinner, planeWave,
      hmul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
  · simp [hz]

private theorem integrableOn_planeWave {D : Set ℂ} (hDfin : volume D < ∞) (a : ℂ) :
    IntegrableOn (planeWave a) D :=
  IntegrableOn.of_bound hDfin (continuous_planeWave a).aestronglyMeasurable 1
    (Eventually.of_forall fun z => (norm_planeWave a z).le)

/-- A finite sum of plane waves with nonzero frequencies has vanishing integral in the limit. -/
theorem tendsto_setIntegral_waveSum {ι : Type*} [Fintype ι] {a : ι → ℂ}
    {k : ℕ → ℝ} {D : Set ℂ} (hD : MeasurableSet D) (hDfin : volume D < ∞)
    (hk : Tendsto k atTop atTop) (ha : ∀ j, a j ≠ 0) :
    Tendsto (fun n => ∫ z in D, waveSum a (k n) z) atTop (𝓝 0) := by
  convert (tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_setIntegral_planeWave hD hk (ha j)) using 1
  · funext n
    exact integral_finsetSum _ fun j _ => integrableOn_planeWave hDfin (k n * a j)
  · simp

private theorem planeWave_mul_conj (a b z : ℂ) :
    planeWave a z * conj (planeWave b z) = planeWave (a - b) z := by
  simp only [planeWave, ← exp_conj, map_mul, map_ofNat, conj_ofReal, conj_I, ← exp_add,
    sub_mul, sub_re, ofReal_sub]
  congr 1
  ring

private theorem norm_waveSum_sq {ι : Type*} [Fintype ι] (a : ι → ℂ) (k : ℝ) (z : ℂ) :
    ‖waveSum a k z‖ ^ 2 = ∑ j, ∑ l, (planeWave (k * (a j - a l)) z).re := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (normSq (waveSum a k z))]
  rw [← Complex.mul_conj]
  simp only [waveSum, map_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, planeWave_mul_conj, ← mul_sub, Complex.re_sum]

/-- For distinct frequencies, the limiting squared-norm integral equals the number of waves
multiplied by the volume of the integration set. -/
theorem tendsto_setIntegral_norm_waveSum_sq {ι : Type*} [Fintype ι] {a : ι → ℂ}
    {k : ℕ → ℝ} {D : Set ℂ} (hD : MeasurableSet D) (hDfin : volume D < ∞)
    (hk : Tendsto k atTop atTop) (ha : Function.Injective a) :
    Tendsto (fun n => ∫ z in D, ‖waveSum a (k n) z‖ ^ 2) atTop
      (𝓝 ((Fintype.card ι : ℝ) * volume.real D)) := by
  classical
  have hint (n : ℕ) (j l : ι) :
      IntegrableOn (fun z => (planeWave (k n * (a j - a l)) z).re) D :=
    (integrableOn_planeWave hDfin _).re
  have hrow (j : ι) : Tendsto
      (fun n => ∑ l, ∫ z in D, (planeWave (k n * (a j - a l)) z).re) atTop
      (𝓝 (volume.real D)) := by
    have hterm (l : ι) : Tendsto
        (fun n => ∫ z in D, (planeWave (k n * (a j - a l)) z).re) atTop
        (𝓝 (if j = l then volume.real D else 0)) := by
      by_cases hjl : j = l
      · subst l
        simp [planeWave, integral_const]
      · have hreal (n : ℕ) : (∫ z in D, (planeWave (k n * (a j - a l)) z).re) =
            (∫ z in D, planeWave (k n * (a j - a l)) z).re :=
          integral_re (integrableOn_planeWave hDfin _)
        simp_rw [hreal, ite_eq_right hjl]
        change Tendsto (re ∘ fun n => ∫ z in D, planeWave (k n * (a j - a l)) z)
          atTop (𝓝 (re 0))
        exact Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_setIntegral_planeWave (a := a j - a l) hD hk (sub_ne_zero.mpr (ha.ne hjl)))
    simpa using (tendsto_finsetSum Finset.univ fun l _ => hterm l)
  convert (tendsto_finsetSum Finset.univ fun j _ => hrow j) using 1
  · funext n
    simp_rw [norm_waveSum_sq, integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun l _ => hint n j l)), integral_finsetSum _ (fun l _ => hint n _ l)]
  · simp [nsmul_eq_mul]

end TDCSG.Five

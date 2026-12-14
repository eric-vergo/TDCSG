/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenModesGap

/-!
# Fibonacci waves against integrable weights

The five wave sum converges weakly against every integrable weight.
The square of its absolute value converges against the same tests to
the constant five. The proofs work for area restricted to any measurable set.
-/

@[expose] public section

open Complex Filter MeasureTheory TDCSG.CriticalRadius
open scoped ComplexConjugate FourierTransform Real RealInnerProductSpace Topology goldenRatio

namespace TDCSG.Five

private theorem tendsto_integral_weighted_planeWave {a : ℂ} {k : ℕ → ℝ}
    {D : Set ℂ} (hD : MeasurableSet D) (hk : Tendsto k atTop atTop)
    (ha : a ≠ 0) (f : ℂ → ℂ) :
    Tendsto (fun n ↦ ∫ z in D, planeWave (k n * a) z * f z) atTop (𝓝 0) := by
  have hfreq : Tendsto (fun n ↦ -(k n • conj a)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_neg, norm_smul, Complex.norm_conj, Function.comp_apply] using
      (tendsto_norm_atTop_atTop.comp hk).atTop_mul_const (norm_pos_iff.mpr ha)
  convert (tendsto_integral_exp_inner_smul_cocompact (D.indicator f)).comp hfreq using 1
  funext n
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ D
  · have hinner : ⟪z, conj a⟫ = (a * z).re := by
      rw [real_inner_comm, Complex.inner, Complex.conj_conj, mul_comm]
    have hmul : (((k n : ℂ) * a) * z).re = k n * (a * z).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    simp only [Set.indicator_of_mem hz, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, inner_neg_right, neg_neg, real_inner_smul_right, hinner, planeWave,
      hmul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 2
    ring
  · simp [hz]

private theorem integrableOn_planeWave_mul {f : ℂ → ℂ} {D : Set ℂ}
    (hf : IntegrableOn f D) (a : ℂ) :
    IntegrableOn (fun z ↦ planeWave a z * f z) D :=
  (show Integrable f (volume.restrict D) from hf).norm.mono'
    ((continuous_planeWave a).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by rw [norm_mul, norm_planeWave, one_mul])

private theorem normSq_waveSum_eq_sum {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (k : ℝ) (z : ℂ) :
    (‖waveSum a k z‖ ^ 2 : ℂ) = ∑ j, ∑ l, planeWave (k * (a j - a l)) z := by
  have h (u v : ℂ) : planeWave u z * conj (planeWave v z) = planeWave (u - v) z := by
    simp only [planeWave, ← exp_conj, map_mul, map_ofNat, conj_ofReal, conj_I, ← exp_add,
      sub_mul, sub_re, ofReal_sub]
    congr 1
    ring
  rw [← ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  simp only [waveSum, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, h, ← mul_sub]

/-- The five Fibonacci waves have vanishing integral against any integrable weight. -/
theorem tendsto_integral_goldenMode_mul {D : Set ℂ} (hD : MeasurableSet D)
    {f : ℂ → ℂ} (hf : IntegrableOn f D) :
    Tendsto (fun n ↦ ∫ z in D, goldenMode n z * f z) atTop (𝓝 0) := by
  simp_rw [goldenMode, waveSum, Finset.sum_mul,
    integral_finsetSum _ (fun j _ ↦ integrableOn_planeWave_mul hf (goldenFrequency _ * dir j))]
  simpa using tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_integral_weighted_planeWave hD tendsto_goldenFrequency (dir_ne_zero j) f

/-- The five diagonal terms survive against every integrable weight. -/
theorem tendsto_integral_norm_goldenMode_sq_mul {D : Set ℂ} (hD : MeasurableSet D)
    {f : ℂ → ℂ} (hf : IntegrableOn f D) :
    Tendsto (fun n ↦ ∫ z in D, (‖goldenMode n z‖ ^ 2 : ℂ) * f z) atTop
      (𝓝 (5 * ∫ z in D, f z)) := by
  classical
  have hdir : Function.Injective dir := fun i j h ↦
    Fin.ext (isPrimitiveRoot_zeta.pow_inj i.isLt j.isLt h)
  have hint (n : ℕ) (j l : Fin 5) : IntegrableOn
      (fun z ↦ planeWave (goldenFrequency n * (dir j - dir l)) z * f z) D :=
    integrableOn_planeWave_mul hf _
  have hrow (j : Fin 5) : Tendsto
      (fun n ↦ ∑ l, ∫ z in D, planeWave (goldenFrequency n * (dir j - dir l)) z * f z)
      atTop (𝓝 (∫ z in D, f z)) := by
    have hterm (l : Fin 5) : Tendsto
        (fun n ↦ ∫ z in D, planeWave (goldenFrequency n * (dir j - dir l)) z * f z)
        atTop (𝓝 (if j = l then ∫ z in D, f z else 0)) := by
      by_cases hjl : j = l
      · subst l
        simp [planeWave]
      · rw [ite_eq_right hjl]
        exact tendsto_integral_weighted_planeWave hD tendsto_goldenFrequency
          (sub_ne_zero.mpr (hdir.ne hjl)) f
    simpa using tendsto_finsetSum Finset.univ fun l _ ↦ hterm l
  simp_rw [goldenMode, normSq_waveSum_eq_sum, Finset.sum_mul,
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun l _ ↦ hint _ j l)),
      integral_finsetSum _ (fun l _ ↦ hint _ _ l)]
  simpa [nsmul_eq_mul] using tendsto_finsetSum Finset.univ fun j _ ↦ hrow j

private theorem goldenMode_defect_letter_le (n : ℕ) (r : ℝ) (l : Letter) (z : ℂ) :
    ‖goldenMode n (l.perm 5 r z) - goldenMode n z‖ ≤ 20 * π * |ψ| ^ n := by
  cases l with
  | a => simpa only [Letter.perm, permA_apply] using (goldenMode_defect_le n r z).1
  | b => simpa only [Letter.perm, permB_apply] using (goldenMode_defect_le n r z).2
  | aInv =>
    have h := (goldenMode_defect_le n r ((permA 5 r).symm z)).1
    rw [← permA_apply, (permA 5 r).apply_symm_apply, norm_sub_rev] at h
    exact h
  | bInv =>
    have h := (goldenMode_defect_le n r ((permB 5 r).symm z)).2
    rw [← permB_apply, (permB 5 r).apply_symm_apply, norm_sub_rev] at h
    exact h

/-- The uniform wave defect grows at most linearly with the literal word length,
including inverse and inactive letters. -/
theorem goldenMode_defect_applyWord_le (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) :
    ‖goldenMode n (applyWord 5 r w z) - goldenMode n z‖ ≤
      w.length * (20 * π * |ψ| ^ n) := by
  induction w generalizing z with
  | nil => simp [applyWord]
  | cons l w ih =>
    simp only [applyWord, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    simp_rw [← dist_eq_norm] at ih ⊢
    exact (dist_triangle _ (goldenMode n (l.perm 5 r z)) _).trans
      (add_le_add (ih _) (by rw [dist_eq_norm]; exact goldenMode_defect_letter_le n r l z))

/-- A negative-contrast point cannot be the output of a short word with input
in the support of the positive part of the same wave. -/
theorem applyWord_not_mem_negative_goldenMode {n : ℕ} {r η : ℝ} {w : List Letter}
    {z : ℂ} (h : w.length * (20 * π * |ψ| ^ n) ≤ η)
    (hz : 0 ≤ (goldenMode n z).re) :
    -η ≤ (goldenMode n (applyWord 5 r w z)).re := by
  have h₁ := (goldenMode_defect_applyWord_le n r w z).trans h
  have h₂ := (Complex.abs_re_le_norm (goldenMode n (applyWord 5 r w z) - goldenMode n z)).trans h₁
  rw [Complex.sub_re, abs_le] at h₂
  linarith only [h₂.1, hz]

end TDCSG.Five

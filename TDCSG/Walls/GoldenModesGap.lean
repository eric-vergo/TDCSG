/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenModesEnergy
public import TDCSG.Walls.WaveIntegrals

/-!
# No Poincaré inequality for the fivefold disk generators

For every positive radius, the centred Fibonacci modes have limiting squared
norm five times the area of the two disks. Both generator defects tend to zero
in squared norm. Thus for every real constant `C` there is a continuous function
of integral zero whose squared norm is strictly greater than `C` times the sum
of the two squared defects. All integrals use unnormalized area on the union.
-/

@[expose] public section

open MeasureTheory Filter Metric Topology TDCSG.Supercritical

namespace TDCSG.Five

/-- Each of the five nonzero frequencies has vanishing integral in the limit. -/
theorem tendsto_integral_goldenMode (r : ℝ) :
    Tendsto (fun n ↦ ∫ z in closedUnion r, goldenMode n z) atTop (𝓝 0) :=
  tendsto_setIntegral_waveSum (isCompact_closedUnion r).measurableSet
    (isCompact_closedUnion r).measure_lt_top tendsto_goldenFrequency dir_ne_zero

/-- The five diagonal terms survive in the squared norm. -/
theorem tendsto_integral_norm_goldenMode_sq (r : ℝ) :
    Tendsto (fun n ↦ ∫ z in closedUnion r, ‖goldenMode n z‖ ^ 2) atTop
      (𝓝 (5 * volume.real (closedUnion r))) := by
  have hdir : Function.Injective dir := fun i j h ↦
    Fin.ext (isPrimitiveRoot_zeta.pow_inj i.isLt j.isLt h)
  simpa only [goldenMode, Fintype.card_fin, Nat.cast_ofNat] using
    tendsto_setIntegral_norm_waveSum_sq (isCompact_closedUnion r).measurableSet
      (isCompact_closedUnion r).measure_lt_top tendsto_goldenFrequency hdir

private theorem integral_norm_sub_sq {D : Set ℂ} (hD : IsCompact D)
    {f : ℂ → ℂ} (hf : Continuous f) (c : ℂ) :
    (∫ z in D, ‖f z - c‖ ^ 2) = (∫ z in D, ‖f z‖ ^ 2) -
      2 * inner ℝ c (∫ z in D, f z) + volume.real D * ‖c‖ ^ 2 := by
  have hi : IntegrableOn f D := hf.continuousOn.integrableOn_compact hD
  have hsq : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) D :=
    (hf.norm.pow 2).continuousOn.integrableOn_compact hD
  have hc : IntegrableOn (fun z ↦ inner ℝ c (f z)) D :=
    (continuous_const.inner hf).continuousOn.integrableOn_compact hD
  have he : (∫ z in D, inner ℝ c (f z)) = inner ℝ c (∫ z in D, f z) :=
    (innerSL ℝ c).integral_comp_comm hi
  simp_rw [norm_sub_sq_real, real_inner_comm c]
  have hsub : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 - 2 * inner ℝ c (f z)) D :=
    hsq.integrable.sub (hc.integrable.const_mul 2)
  rw [integral_add hsub (integrableOn_const hD.measure_lt_top.ne),
    integral_sub hsq (hc.integrable.const_mul 2), integral_const_mul, he,
    setIntegral_const, smul_eq_mul]

/-- Removing the mean leaves the limiting squared norm unchanged. -/
theorem tendsto_integral_norm_centeredGoldenMode_sq (r : ℝ) :
    Tendsto (fun n ↦ ∫ z in closedUnion r, ‖centeredGoldenMode r n z‖ ^ 2) atTop
      (𝓝 (5 * volume.real (closedUnion r))) := by
  have hi := tendsto_integral_goldenMode r
  have hm := hi.const_smul (volume.real (closedUnion r))⁻¹
  simp_rw [centeredGoldenMode,
    integral_norm_sub_sq (isCompact_closedUnion r) (continuous_goldenMode _)]
  simpa using ((tendsto_integral_norm_goldenMode_sq r).sub
    ((hm.inner (𝕜 := ℝ) hi).const_mul 2)).add
      ((hm.norm.pow 2).const_mul (volume.real (closedUnion r)))

/-- No constant bounds the squared norm of a continuous mean-zero function
by the sum of the squared defects for the two fivefold generators. -/
theorem no_poincare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (∫ z in closedUnion r, f z) = 0 ∧
      (∀ g : ℂ → ℂ, g = genA 5 r ∨ g = genB 5 r →
        IntegrableOn (fun z ↦ ‖f (g z) - f z‖ ^ 2) (closedUnion r)) ∧
      C * ((∫ z in closedUnion r, ‖f (genA 5 r z) - f z‖ ^ 2) +
        ∫ z in closedUnion r, ‖f (genB 5 r z) - f z‖ ^ 2) <
        ∫ z in closedUnion r, ‖f z‖ ^ 2 := by
  have ha := tendsto_integral_centeredGoldenMode_defect r (.inl rfl)
  have hb := tendsto_integral_centeredGoldenMode_defect r (.inr rfl)
  have hp : C * (0 + 0) < 5 * volume.real (closedUnion r) := by
    rw [add_zero, mul_zero]
    exact mul_pos (by norm_num) (volumeReal_closedUnion_pos hr)
  obtain ⟨n, hn⟩ := (((ha.add hb).const_mul C).eventually_lt
    (tendsto_integral_norm_centeredGoldenMode_sq r) hp).exists
  exact ⟨centeredGoldenMode r n, continuous_centeredGoldenMode r n,
    integral_centeredGoldenMode hr n,
    fun _ ↦ integrableOn_centeredGoldenMode_defect r n, hn⟩

end TDCSG.Five

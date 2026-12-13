/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenModes
public import TDCSG.Walls.LocalHaarFive
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Centred modes and their squared defects

On the union of two disks of positive radius, subtracting the area mean
gives a continuous function of integral zero. Its squared defects for the
two disk generators are integrable and their integrals tend to zero.
-/

@[expose] public section

open MeasureTheory Filter Metric Topology TDCSG.Supercritical
open scoped Real goldenRatio

namespace TDCSG.Five

/-- The mode with its area mean on the two disks removed. -/
noncomputable def centeredGoldenMode (r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  goldenMode n z - (volume.real (closedUnion r))⁻¹ • ∫ w in closedUnion r, goldenMode n w

@[fun_prop]
theorem continuous_centeredGoldenMode (r : ℝ) (n : ℕ) : Continuous (centeredGoldenMode r n) :=
  (continuous_goldenMode n).sub continuous_const

theorem volumeReal_closedUnion_pos {r : ℝ} (hr : 0 < r) : 0 < volume.real (closedUnion r) :=
  ENNReal.toReal_pos (volume_closedUnion_pos hr).ne' (volume_closedUnion_ne_top r)

/-- The area normalization gives zero integral at each frequency. -/
theorem integral_centeredGoldenMode {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∫ z in closedUnion r, centeredGoldenMode r n z) = 0 := by
  have hf := (continuous_goldenMode n).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedUnion r)
  unfold centeredGoldenMode
  rw [integral_sub hf (integrableOn_const (volume_closedUnion_ne_top r)),
    setIntegral_const, smul_inv_smul₀ (volumeReal_closedUnion_pos hr).ne', sub_self]

private theorem centered_defect_bound (r : ℝ) (n : ℕ) {g : ℂ → ℂ}
    (hg : g = genA 5 r ∨ g = genB 5 r) (z : ℂ) :
    ‖‖centeredGoldenMode r n (g z) - centeredGoldenMode r n z‖ ^ 2‖ ≤ (20 * π * |ψ| ^ n) ^ 2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _), centeredGoldenMode, centeredGoldenMode,
    sub_sub_sub_cancel_right]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases hg with rfl | rfl
  · exact (goldenMode_defect_le n r z).1
  · exact (goldenMode_defect_le n r z).2

/-- A single generator's squared defect is integrable. The disk test is Borel
and the bound holds on both of its branches. -/
theorem integrableOn_centeredGoldenMode_defect (r : ℝ) (n : ℕ) {g : ℂ → ℂ}
    (hg : g = genA 5 r ∨ g = genB 5 r) :
    IntegrableOn (fun z ↦ ‖centeredGoldenMode r n (g z) - centeredGoldenMode r n z‖ ^ 2)
      (closedUnion r) := by
  have hm : Measurable g := by
    rcases hg with rfl | rfl
    · exact (measurePreserving_diskPerm 5 leftCenter r).measurable
    · exact (measurePreserving_diskPerm 5 rightCenter r).measurable
  have hf := (continuous_centeredGoldenMode r n).measurable
  let := isFiniteMeasure_restrict.mpr (volume_closedUnion_ne_top r)
  refine Integrable.of_bound (((hf.comp hm).sub hf).norm.pow_const 2).aestronglyMeasurable
    ((20 * π * |ψ| ^ n) ^ 2) (Eventually.of_forall (centered_defect_bound r n hg))

/-- The squared defect integral tends to zero for either disk generator. -/
theorem tendsto_integral_centeredGoldenMode_defect (r : ℝ) {g : ℂ → ℂ}
    (hg : g = genA 5 r ∨ g = genB 5 r) :
    Tendsto (fun n ↦ ∫ z in closedUnion r,
      ‖centeredGoldenMode r n (g z) - centeredGoldenMode r n z‖ ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n ↦ (20 * π * |ψ| ^ n) ^ 2 * volume.real (closedUnion r))
    (fun n ↦ norm_setIntegral_le_of_norm_le_const (volume_closedUnion_ne_top r).lt_top ?_) ?_
  · exact fun z _ ↦ centered_defect_bound r n hg z
  · simpa using (tendsto_goldenMode_bound.pow 2).mul_const (volume.real (closedUnion r))

end TDCSG.Five

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DiffuseWindowBasic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Complex area Hilbert space and occupation projections -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Walls.OrbitMeter

namespace TDCSG.Physics.DiffuseWindow

open scoped InnerProductSpace ComplexConjugate

/-- The finite orthogonal sum of area spaces, with one summand per radius. -/
abbrev Space (ι : Type) := PiLp 2 fun _ : ι ↦ Lp ℂ 2 (volume : Measure ℂ)

variable {ι : Type} [Fintype ι]

def cut (r : ℝ) (z : ℂ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    Lp ℂ 2 (volume : Measure ℂ) :=
  ((Lp.memLp f).indicator (((isClosed_closedSublevel r).measurableSet.preimage
    (measurable_const.sub measurable_id : Measurable (fun x ↦ z - x))).nullMeasurableSet)).toLp _

private theorem cut_ae (r : ℝ) (z : ℂ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ∀ᵐ x ∂volume, cut r z f x = value r x z * f x := by
  have h := ((Lp.memLp f).indicator (((isClosed_closedSublevel r).measurableSet.preimage
    (measurable_const.sub measurable_id : Measurable (fun x ↦ z - x))).nullMeasurableSet))
  filter_upwards [h.coeFn_toLp] with x hx
  unfold cut
  rw [hx]
  by_cases h : z - x ∈ closedSublevel r <;>
    simp [value, window, indicator, h]

def siteLinear (r : ι → ℝ) (z : ℂ) : Space ι →ₗ[ℂ] Space ι where
  toFun f := WithLp.toLp 2 fun i ↦ cut (r i) z (f i)
  map_add' f g := by
    refine PiLp.ext fun i ↦ Lp.ext ?_
    change ⇑(cut (r i) z (f i + g i)) =ᵐ[volume] ⇑(cut (r i) z (f i) + cut (r i) z (g i))
    filter_upwards [cut_ae (r i) z (f i + g i), Lp.coeFn_add (f i) (g i),
      Lp.coeFn_add (cut (r i) z (f i)) (cut (r i) z (g i)),
      cut_ae (r i) z (f i), cut_ae (r i) z (g i)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, Pi.add_apply, h₄, h₅, mul_add]
  map_smul' c f := by
    refine PiLp.ext fun i ↦ Lp.ext ?_
    change ⇑(cut (r i) z (c • f i)) =ᵐ[volume] ⇑(c • cut (r i) z (f i))
    filter_upwards [cut_ae (r i) z (c • f i), Lp.coeFn_smul c (f i),
      Lp.coeFn_smul c (cut (r i) z (f i)), cut_ae (r i) z (f i)] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, Pi.smul_apply, h₄, smul_eq_mul, mul_left_comm]

/-- Occupation at physical input `z`, as multiplication on each sector. -/
def site (r : ι → ℝ) (z : ℂ) : Space ι →L[ℂ] Space ι :=
  (siteLinear r z).mkContinuous 1 fun f ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) _
    filter_upwards [cut_ae (r i) z (f i)] with x hx
    change ‖cut (r i) z (f i) x‖ ≤ ‖f i x‖
    rw [hx]
    by_cases h : z - x ∈ closedSublevel (r i) <;> simp [value, window, h]

theorem site_ae (r : ι → ℝ) (z : ℂ) (f : Space ι) (i : ι) :
    ∀ᵐ x ∂volume, site r z f i x = value (r i) x z * f i x := cut_ae _ _ _

theorem site_idem (r : ι → ℝ) (z : ℂ) : site r z * site r z = site r z := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun i ↦ Lp.ext ?_
  rw [mul_apply_eq_comp]
  filter_upwards [site_ae r z (site r z f) i, site_ae r z f i] with x h₁ h₂
  rw [h₁, h₂]
  by_cases h : z - x ∈ closedSublevel (r i) <;> simp [value, window, h]

theorem site_selfAdjoint (r : ι → ℝ) (z : ℂ) : IsSelfAdjoint (site r z) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪site r z f, g⟫_ℂ = ⟪f, site r z g⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [site_ae r z f i, site_ae r z g i] with x h₁ h₂
  simp only [h₁, h₂, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end TDCSG.Physics.DiffuseWindow

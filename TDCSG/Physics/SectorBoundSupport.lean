/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.DiffuseWindowBasic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Supports of nonnegative area convolutions -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Pointwise Topology

namespace TDCSG.Physics.SectorBound

open DiffuseWindow (conv)

/-- The closed support of area restricted to the set where a density is nonzero. -/
def essentialSupport (f : ℂ → ℝ) : Set ℂ :=
  (volume.restrict (support f)).support

theorem isClosed_essentialSupport (f : ℂ → ℝ) : IsClosed (essentialSupport f) :=
  Measure.isClosed_support

theorem essentialSupport_subset_tsupport (f : ℂ → ℝ) : essentialSupport f ⊆ tsupport f :=
  Measure.support_restrict_subset.trans inter_subset_left

theorem essentialSupport_congr {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) :
    essentialSupport f = essentialSupport g := by
  unfold essentialSupport
  have he : support f =ᵐ[volume] support g :=
    h.mono fun x hx ↦ by simp only [mem_support, hx]
  rw [Measure.restrict_congr_set he]

theorem ae_eq_zero_of_notMem_essentialSupport {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∀ᵐ x ∂volume, x ∉ essentialSupport f → f x = 0 := by
  have h : ∀ᵐ x ∂volume.restrict (support f), x ∈ essentialSupport f := Measure.support_mem_ae
  filter_upwards [(ae_restrict_iff'₀ hf.nullMeasurableSet_support).mp h] with x h hx
  exact notMem_support.mp (mt h hx)

private theorem integral_ball_pos {f : ℂ → ℝ} (hf : Integrable f volume) (hf₀ : 0 ≤ f)
    {x : ℂ} (hx : x ∈ essentialSupport f) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y, (ball x ε).indicator f y := by
  rw [integral_indicator measurableSet_ball,
    setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hf₀) hf.integrableOn,
    inter_comm, ← Measure.restrict_apply measurableSet_ball]
  exact (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hε)

private theorem integrable_mul_sub {f g : ℂ → ℝ} (hf : Integrable f volume)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (z : ℂ) :
    Integrable (fun x ↦ f x * g (z - x)) volume :=
  hf.mul_bdd (hg.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_left_of_right_invariant volume z)) (.of_forall fun x ↦ hC (z - x))

theorem conv_nonneg {f g : ℂ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (z : ℂ) :
    0 ≤ conv f g z := by
  rw [conv, convolution_mul]
  exact integral_nonneg fun x ↦ mul_nonneg (hf x) (hg _)

/-- A bounded nonnegative window and an integrable nonnegative density have
convolution support given by the sum of their compact essential supports. -/
theorem tsupport_conv {f g : ℂ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1)
    (hcf : IsCompact (essentialSupport f)) (hcg : IsCompact (essentialSupport g)) :
    tsupport (conv f g) = essentialSupport f + essentialSupport g := by
  have hgB (x : ℂ) : ‖g x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hg₀ x)]; exact hg₁ x
  apply le_antisymm
  · apply closure_minimal _ (hcf.add hcg).isClosed
    intro z hz
    by_contra hz'
    apply hz
    rw [conv, convolution_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_eq_zero_of_notMem_essentialSupport hf.aestronglyMeasurable,
      (quasiMeasurePreserving_sub_left_of_right_invariant volume z).ae
        (ae_eq_zero_of_notMem_essentialSupport hg.aestronglyMeasurable)] with x hxf hxg
    change f x * g (z - x) = 0
    by_cases hx : x ∈ essentialSupport f
    · have hzx : z - x ∉ essentialSupport g :=
        fun h ↦ hz' (mem_add.mpr ⟨x, hx, z - x, h, add_sub_cancel x z⟩)
      rw [hxg hzx, mul_zero]
    · rw [hxf hx, zero_mul]
  · rintro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let F := (ball x (ε / 2)).indicator f
    let G := (ball y (ε / 2)).indicator g
    have hF : Integrable F volume := hf.indicator measurableSet_ball
    have hG : Integrable G volume := hg.indicator measurableSet_ball
    have hG₀ : 0 ≤ G := fun u ↦ indicator_nonneg (fun u _ ↦ hg₀ u) u
    have hG₁ (u : ℂ) : G u ≤ g u := indicator_le_self' (fun u _ ↦ hg₀ u) _
    have hFB (u : ℂ) : F u ≤ f u := indicator_le_self' (fun u _ ↦ hf₀ u) _
    have hint : 0 < ∫ z, conv F G z := by
      rw [conv, integral_convolution _ hF hG]
      exact mul_pos (integral_ball_pos hf hf₀ hx (half_pos hε))
        (integral_ball_pos hg hg₀ hy (half_pos hε))
    obtain ⟨z, hz⟩ : ∃ z, 0 < conv F G z := by
      by_contra! h
      exact hint.not_ge (integral_nonpos h)
    have hmono : conv F G z ≤ conv f g z := by
      rw [conv, conv, convolution_mul, convolution_mul]
      refine integral_mono (integrable_mul_sub hF hG.aestronglyMeasurable (C := 1) ?_ z)
        (integrable_mul_sub hf hg.aestronglyMeasurable hgB z) fun u ↦
          mul_le_mul (hFB u) (hG₁ _) (hG₀ _) (hf₀ _)
      intro u
      rw [Real.norm_of_nonneg (hG₀ u)]
      exact (hG₁ u).trans (hg₁ u)
    refine ⟨z, (hz.trans_le hmono).ne', ?_⟩
    have hpair : z ∈ support F + support G :=
      support_convolution_subset (L := ContinuousLinearMap.mul ℝ ℝ) hz.ne'
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hpair
    have ha' : dist a x < ε / 2 := by
      by_contra h
      exact ha (indicator_of_notMem (show a ∉ ball x (ε / 2) from h) _)
    have hb' : dist b y < ε / 2 := by
      by_contra h
      exact hb (indicator_of_notMem (show b ∉ ball y (ε / 2) from h) _)
    rw [dist_comm]
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)

/-- The total mass of a convolution is the product of the two masses. -/
theorem integral_conv {f g : ℂ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ z, conv f g z) = (∫ x, f x) * ∫ x, g x :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- Convolution against a bounded integrable window gives a continuous reading
even when the integrable offset density itself has no continuous representative. -/
theorem continuous_conv {f g : ℂ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hgB : ∀ x, ‖g x‖ ≤ 1) : Continuous (conv f g) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨F, hF, hFi⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0 < ε / 3 by positivity)
  have hcont : Continuous (conv F g) := by
    rw [DiffuseWindow.conv_comm, conv]
    exact BddAbove.continuous_convolution_right_of_integrable _
      ⟨‖F‖, by rintro _ ⟨x, rfl⟩; exact F.norm_coe_le_norm x⟩ hg F.continuous
  have hnear (u : ℂ) : dist (conv f g u) (conv F g u) ≤ ε / 3 := by
    rw [Real.dist_eq, ← Real.norm_eq_abs, conv, conv, convolution_mul, convolution_mul,
      ← integral_sub (integrable_mul_sub hf hg.aestronglyMeasurable hgB u)
        (integrable_mul_sub hFi hg.aestronglyMeasurable hgB u)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((integrable_mul_sub hf hg.aestronglyMeasurable hgB u).sub
        (integrable_mul_sub hFi hg.aestronglyMeasurable hgB u)).norm
      (hf.sub hFi).norm fun x ↦ ?_).trans hF)
    change ‖f x * g (u - x) - F x * g (u - x)‖ ≤ ‖f x - F x‖
    rw [← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hgB _)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have hzu := dist_triangle4 (conv f g u) (conv F g u) (conv F g z) (conv f g z)
  have hz : dist (conv F g z) (conv f g z) ≤ ε / 3 := by
    simpa only [dist_comm (conv F g z) (conv f g z)] using hnear z
  linarith [hnear u, h hu, hz]

end TDCSG.Physics.SectorBound

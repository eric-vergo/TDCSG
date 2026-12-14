/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinPropagation

/-!
# Pointwise detector fields and the fivefold spatial algebra

An essentially bounded measurable operator field on the detector defines a
bounded operator on the area register. Its adjoint acts by the pointwise
adjoint. A disk pullback has the inverse pullback as its adjoint.
-/

public section

open ContinuousLinearMap Filter MeasureTheory TDCSG.Supercritical

namespace TDCSG.Five

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {r C : ℝ} {A : ℂ → E →L[ℂ] E}

local notation "μ" => volume.restrict (closedUnion r)

private theorem memLp_detectorField (hA : AEStronglyMeasurable A μ)
    (hC : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) (f : SpatialL2 r E) :
    MemLp (fun z ↦ A z (f z)) 2 μ := by
  have hf := ((Lp.memLp f).norm.const_smul C)
  refine hf.mono' ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hA
      (Lp.aestronglyMeasurable f)
  · exact hC.mono fun z hz ↦ ((A z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

/-- Apply an essentially bounded measurable field of detector operators pointwise. -/
noncomputable def detectorMultiplier (hA : AEStronglyMeasurable A μ)
    (hC : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) : SpatialL2 r E →L[ℂ] SpatialL2 r E :=
  let P (f : SpatialL2 r E) := (memLp_detectorField hA hC f).toLp (fun z ↦ A z (f z))
  have hP (f : SpatialL2 r E) : P f =ᵐ[μ] fun z ↦ A z (f z) :=
    (memLp_detectorField hA hC f).coeFn_toLp
  LinearMap.mkContinuous
    { toFun := P
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hP (f + g), hP f, hP g, Lp.coeFn_add f g, Lp.coeFn_add (P f) (P g)]
          with z h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁, h₄, h₅, h₂, h₃, map_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hP (c • f), hP f, Lp.coeFn_smul c f, Lp.coeFn_smul c (P f)]
          with z h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply] at h₃ h₄
        rw [RingHom.id_apply, h₁, h₃, h₄, h₂, map_smul] }
    C fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| (hP f).mp <| hC.mono fun z hz he ↦ by
      change ‖P f z‖ ≤ C * ‖f z‖
      rw [he]
      exact ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

theorem ae_detectorMultiplier_apply (hA : AEStronglyMeasurable A μ)
    (hC : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) (f : SpatialL2 r E) :
    detectorMultiplier hA hC f =ᵐ[μ] fun z ↦ A z (f z) :=
  (memLp_detectorField hA hC f).coeFn_toLp

theorem detectorMultiplier_mem_spatialAlgebra (hA : AEStronglyMeasurable A μ)
    (hC : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) :
    detectorMultiplier hA hC ∈ spatialAlgebra (E := E) r := by
  exact Subalgebra.le_topologicalClosure _ <| Algebra.subset_adjoin <|
    Or.inr ⟨A, ae_detectorMultiplier_apply hA hC⟩

theorem diskPullback_mem_spatialAlgebra (g : GG 5 5 r r) :
    diskPullback (E := E) r g ∈ spatialAlgebra (E := E) r := by
  exact Subalgebra.le_topologicalClosure _ <| Algebra.subset_adjoin <| Or.inl ⟨g, rfl⟩

variable [CompleteSpace E]

theorem adjoint_detectorMultiplier_mem_spatialAlgebra (hA : AEStronglyMeasurable A μ)
    (hC : ∀ᵐ z ∂μ, ‖A z‖ ≤ C) :
    (detectorMultiplier hA hC).adjoint ∈ spatialAlgebra (E := E) r := by
  have hA' : AEStronglyMeasurable (fun z ↦ (A z).adjoint) μ :=
    continuous_star.comp_aestronglyMeasurable hA
  have hC' : ∀ᵐ z ∂μ, ‖(A z).adjoint‖ ≤ C :=
    hC.mono fun z hz ↦ by simpa only [← star_eq_adjoint, norm_star] using hz
  have he : (detectorMultiplier hA hC).adjoint = detectorMultiplier hA' hC' := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_detectorMultiplier_apply hA hC g,
      ae_detectorMultiplier_apply hA' hC' f] with z h₁ h₂
    rw [h₁, h₂, adjoint_inner_right]
  rw [he]
  exact detectorMultiplier_mem_spatialAlgebra hA' hC'

theorem adjoint_diskPullback (g : GG 5 5 r r) :
    (diskPullback (E := E) r g).adjoint = diskPullback r g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro h
  rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
  have hg := diskInvariant_restrict_volume r g
  have hi := diskInvariant_restrict_volume r g⁻¹
  have hr := Lp.coeFn_compMeasurePreserving f hi
  let e : ℂ ≃ᵐ ℂ :=
    { toEquiv := g.val
      measurable_toFun := hg.measurable
      measurable_invFun := hi.measurable }
  rw [← hg.integral_comp e.measurableEmbedding (fun z ↦ inner ℂ (h z)
    ((diskPullback r g⁻¹ f) z))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving h hg, hg.quasiMeasurePreserving.ae_eq_comp hr]
    with z hz hf
  change inner ℂ (diskPullback r g h z) (f z) = inner ℂ (h (g.val z))
    ((diskPullback r g⁻¹ f) (g.val z))
  change diskPullback r g h z = h (g.val z) at hz
  change diskPullback r g⁻¹ f (g.val z) = f (g.val.symm (g.val z)) at hf
  rw [hz, hf]
  congr 2
  exact (g.val.symm_apply_apply z).symm

theorem adjoint_diskPullback_mem_spatialAlgebra (g : GG 5 5 r r) :
    (diskPullback (E := E) r g).adjoint ∈ spatialAlgebra (E := E) r := by
  rw [adjoint_diskPullback]
  exact diskPullback_mem_spatialAlgebra g⁻¹

end TDCSG.Five

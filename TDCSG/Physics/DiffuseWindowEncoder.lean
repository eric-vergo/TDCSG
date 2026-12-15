/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DiffuseWindowSpace

/-! # Isometric encoding and scalar compression of every occupation projection -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Walls.OrbitMeter

namespace TDCSG.Physics.DiffuseWindow

open scoped InnerProductSpace ComplexConjugate

namespace Code

variable {ι : Type} [Fintype ι] {r : ι → ℝ} (C : Code r)

theorem memLp (k i : ι) : MemLp (fun x ↦ (C.amp k i x : ℂ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.measurable_ofReal.comp (C.measurable k i)).aestronglyMeasurable).mpr
  simpa [Function.comp_def, Complex.norm_real, Real.norm_eq_abs] using C.integrable k i

/-- One logical basis state as an element of the complex Hilbert space. -/
def state (k : ι) : Space ι := WithLp.toLp 2 fun i ↦ (C.memLp k i).toLp _

theorem state_ae (k i : ι) : ∀ᵐ x ∂volume, C.state k i x = (C.amp k i x : ℂ) :=
  (C.memLp k i).coeFn_toLp

/-- Inner products against a row multiplied by a real mask. -/
theorem inner_multiply (k l : ι) (f : Space ι) (m : ι → ℂ → ℝ)
    (hf : ∀ i, ∀ᵐ x ∂volume, f i x = m i x * C.state l i x) :
    ⟪C.state k, f⟫_ℂ = ↑(∑ i, (∫ x, C.amp k i x * C.amp l i x * m i x)) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf i, C.state_ae k i, C.state_ae l i] with x h hk hl
  simp only [h, hk, hl, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem orthonormal : Orthonormal ℂ C.state := by
  classical
  refine orthonormal_iff_ite.mpr fun k l ↦ ?_
  rw [C.inner_multiply k l (C.state l) (fun _ _ ↦ 1) (fun i ↦ by simp)]
  by_cases h : k = l
  · subst l
    simp [← pow_two, C.norm_sq]
  · simp [C.disjoint k l h, h]

theorem site_entry [DecidableEq ι] (z : ℂ) (k l : ι) :
    ⟪C.state k, site r z (C.state l)⟫_ℂ = if k = l then (C.profile z : ℂ) else 0 := by
  rw [C.inner_multiply k l _ (fun i x ↦ value (r i) x z) (site_ae r z _)]
  by_cases h : k = l
  · subst l
    simp [← pow_two, C.reading]
  · simp [C.disjoint k l h, h]

/-- The isometry sending logical coordinates to a coherent sum of diffuse states. -/
def encoder : EuclideanSpace ℂ ι →ₗᵢ[ℂ] Space ι :=
  LinearMap.isometryOfInner {
    toFun := fun x ↦ ∑ i, x i • C.state i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, smul_smul]
  } fun x y ↦ by
    change ⟪∑ i, x i • C.state i, ∑ i, y i • C.state i⟫_ℂ = _
    rw [C.orthonormal.inner_sum, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem encoder_apply (x : EuclideanSpace ℂ ι) : C.encoder x = ∑ i, x i • C.state i := rfl

@[simp]
theorem encoder_basis (k : ι) : C.encoder (EuclideanSpace.basisFun ι ℂ k) = C.state k := by
  classical
  simp [encoder_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_smul]

/-- The same isometry works at every physical input, on arbitrary complex superpositions. -/
theorem compress (z : ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪C.encoder x, site r z (C.encoder y)⟫_ℂ = (C.profile z : ℂ) * ⟪x, y⟫_ℂ := by
  classical
  rw [encoder_apply, encoder_apply, sum_inner, map_sum, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [inner_sum, inner_smul_left, inner_smul_right, site_entry, RCLike.inner_apply, mul_ite]
  ring

/-- Operator form of scalar compression on the logical space. -/
theorem adjoint_compress (z : ℂ) :
    (ContinuousLinearMap.adjoint C.encoder.toContinuousLinearMap).comp
      ((site r z).comp C.encoder.toContinuousLinearMap) =
        (C.profile z : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, C.compress, smul_apply, inner_smul_right]
  rfl

theorem integrable_reading (z : ℂ) (k i : ι) :
    Integrable (fun x ↦ C.amp k i x ^ 2 * value (r i) x z) volume := by
  have hm : Measurable (fun x ↦ value (r i) x z) :=
    (measurable_window _).comp (measurable_const.sub measurable_id)
  apply (C.integrable k i).mul_bdd (c := 1) hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [value, Real.norm_eq_abs, abs_of_nonneg (window_nonneg _ _)]
    exact window_le_one _ _

theorem profile_mem (z : ℂ) : C.profile z ∈ Icc (0 : ℝ) 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · have hzero := C.normalized
    simp at hzero
  obtain ⟨k⟩ := h
  rw [← C.reading z k]
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (window_nonneg _ _)
  · rw [← C.norm_sq k]
    exact Finset.sum_le_sum fun i _ ↦
      integral_mono (C.integrable_reading z k i) (C.integrable k i) fun _ ↦
        mul_le_of_le_one_right (sq_nonneg _) (window_le_one _ _)

end Code

end TDCSG.Physics.DiffuseWindow

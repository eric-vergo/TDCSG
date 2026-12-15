/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DiffuseWindowPair
public import TDCSG.Physics.DiffuseWindowFinite
public import TDCSG.Physics.DiffuseWindowEncoder
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Diffuse occupation codes for fivefold windows

`exists_swapped` produces the two-radius code. For any positive finite dimension,
`exists_continuous` uses that many distinct radii. In both cases `Code.adjoint_compress`
holds for all physical inputs. `Swapped.joint_entry` tests the stronger readout that
also reveals the radius.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Walls.OrbitMeter

namespace TDCSG.Physics.DiffuseWindow

open scoped lp InnerProductSpace

namespace Code

variable {ι : Type} [Fintype ι] {r : ι → ℝ} (C : Code r)

/-- Integrating the site readings recovers the mean area under the radius prior. -/
theorem integral_profile :
    ∫ z, C.profile z = ∑ i, C.prior i * volume.real (closedSublevel (r i)) := by
  rcases isEmpty_or_nonempty ι with h | h
  · have hzero := C.normalized
    simp at hzero
  obtain ⟨k⟩ := h
  let f := fun i (x : ℂ) ↦ C.amp k i x ^ 2
  have hp : C.profile = fun z ↦ ∑ i, conv (f i) (window (r i)) z := by
    funext z
    exact (C.reading z k).symm
  have hi (i : ι) := (density_window (C.above i)).integrable
  rw [hp]
  simp only [conv, f]
  rw [integral_finsetSum _ (fun i _ ↦
    (C.integrable k i).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (hi i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_convolution _ (C.integrable k i) (hi i), C.mass, integral_window]
  rfl

theorem integral_profile_pos : 0 < ∫ z, C.profile z := by
  rcases isEmpty_or_nonempty ι with h | h
  · have hzero := C.normalized
    simp at hzero
  rw [C.integral_profile]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (C.positive i) (area_pos (C.above i)))
    Finset.univ_nonempty

/-- Even allowing a change on an area-null set, no sector amplitude equals
the coefficients of a counting-space vector along an injective chart. -/
theorem not_counting (k i : ι) {Pattern : Type*} (row : ℂ → Pattern)
    (hrow : Function.Injective row) (w : ℓ²(Pattern, ℂ)) :
    ¬(∀ᵐ x ∂volume, C.state k i x = w (row x)) := by
  intro hw
  have hs : Summable (fun a ↦ ‖w a‖ ^ 2) := by
    simpa using (lp.hasSum_norm (by simp) w).summable
  have he : ∀ᵐ x ∂volume, ‖w (row x)‖ ^ 2 = 0 :=
    ae_iff.mpr ((hs.comp_injective hrow).countable_support.measure_zero volume)
  have hzero : (fun x ↦ C.amp k i x ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [he, hw, C.state_ae k i] with x hx hv ha
    rw [← hv, ha] at hx
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hp := C.positive i
  rw [← C.mass k i, integral_congr_ae hzero] at hp
  simp at hp

private theorem component_compress (i : ι) (P : Space ι →L[ℂ] Space ι) (m : ℂ → ℝ)
    (hm : ∀ f, ∀ᵐ u ∂volume, P f i u = m u * f i u) (x y : EuclideanSpace ℂ ι) :
    ⟪C.encoder x i, P (C.encoder y) i⟫_ℂ =
      ∑ k, (↑(∫ u, C.amp k i u ^ 2 * m u) : ℂ) * ⟪x k, y k⟫_ℂ := by
  classical
  have entry (k l : ι) : ⟪C.state k i, P (C.state l) i⟫_ℂ =
      (↑(∫ u, C.amp k i u * C.amp l i u * m u) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hm (C.state l), C.state_ae k i, C.state_ae l i] with u hu hk hl
    simp only [hu, hk, hl, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  simp only [encoder_apply, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [inner_smul_left, inner_smul_right, entry, RCLike.inner_apply]
    simp_rw [← pow_two]
    ring
  · intro l _ hl
    simp [inner_smul_left, inner_smul_right, entry, C.disjoint k l hl.symm]

/-- Read alone, each sector compresses to its prior times the identity. -/
theorem sector_compress (i : ι) (x y : EuclideanSpace ℂ ι) :
    ⟪C.encoder x i, C.encoder y i⟫_ℂ = (C.prior i : ℂ) * ⟪x, y⟫_ℂ := by
  have h := C.component_compress i 1 (fun _ ↦ 1) (fun f ↦ by simp) x y
  rw [PiLp.inner_apply, Finset.mul_sum]
  simp only [mul_one, C.mass] at h
  exact h

end Code

/-- Jointly resolving the radius and occupied origin gives, up to the common
probability, the logical coordinate projection for that sector. -/
theorem Swapped.joint_compress {r s : ℝ} {C : Code (pair r s)} {t : ℂ} (h : Swapped C t)
    (i : Bool) (x y : EuclideanSpace ℂ Bool) :
    ⟪C.encoder x i, site (pair r s) 0 (C.encoder y) i⟫_ℂ =
      (C.profile 0 : ℂ) * ⟪x i, y i⟫_ℂ := by
  rw [C.component_compress i _ (fun u ↦ value (pair r s i) u 0)
    (fun f ↦ site_ae (pair r s) 0 f i)]
  simp [h.sector_reading, h.profile_zero, apply_ite, ite_mul]

/-- An occupied origin and sector `i` identify logical basis letter `i`. -/
theorem Swapped.joint_entry {r s : ℝ} {C : Code (pair r s)} {t : ℂ} (h : Swapped C t)
    (k i : Bool) :
    ⟪C.state k i, site (pair r s) 0 (C.state k) i⟫_ℂ =
      if k = i then (C.profile 0 : ℂ) else 0 := by
  have he := h.joint_compress i (EuclideanSpace.basisFun Bool ℂ k)
    (EuclideanSpace.basisFun Bool ℂ k)
  rw [C.encoder_basis] at he
  by_cases hk : k = i <;>
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
      hk, eq_comm] using he

end TDCSG.Physics.DiffuseWindow

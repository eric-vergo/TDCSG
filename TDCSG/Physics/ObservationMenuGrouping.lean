/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ObservationMenuBasic

/-!
# Finite postprocessing of occupation measurements
-/

@[expose] public noncomputable section

open Set MeasureTheory
open TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius TDCSG.Walls.OrbitRow
open TDCSG.Walls.OrbitMeter TDCSG.Physics.DiffuseWindow
open scoped InnerProductSpace

namespace TDCSG.Physics.ObservationMenu

variable {n : ℕ} {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]

variable {β : Type} {E : Set ℂ} {r : ι → ℝ} {V : K κ →ₗᵢ[ℂ] Space ι}
  {M : α → K κ →L[ℂ] K κ}

theorem response_univ (r : ι → ℝ) (z : Fin n → Label) (v w : Space ι) :
    response r z univ v w = ⟪v, w⟫_ℂ := by
  simp [response, PiLp.inner_apply, L2.inner_def]

omit [Fintype α] in
/-- All words decoded into a set of outcomes contribute just once. -/
theorem response_group (r : ι → ℝ) (z : Fin n → Label) (d : (Fin n → Bool) → α)
    (s : Finset α) (v w : Space ι) :
    response r z (d ⁻¹' ↑s) v w = ∑ a ∈ s, response r z (d ⁻¹' {a}) v w := by
  classical
  unfold response
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_finsetSum _ (fun a _ ↦ response_integrable r z (d ⁻¹' {a}) v w i)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only
  by_cases h : d (bits z (r i) x) ∈ s
  · rw [Finset.sum_eq_single_of_mem _ h]
    · simp [h]
    · intro a _ ha
      simp [Ne.symm ha]
  · rw [Finset.sum_eq_zero (fun a ha ↦ ?_)]
    · simp [h]
    · have hne : d (bits z (r i) x) ≠ a := fun he ↦ h (he ▸ ha)
      simp [hne]

theorem response_sum (r : ι → ℝ) (z : Fin n → Label) (d : (Fin n → Bool) → α)
    (v w : Space ι) :
    ∑ a, response r z (d ⁻¹' {a}) v w = ⟪v, w⟫_ℂ := by
  rw [← response_group, Finset.coe_univ, preimage_univ, response_univ]

theorem response_fibre [DecidableEq β] (r : ι → ℝ) (z : Fin n → Label)
    (d : (Fin n → Bool) → α) (g : α → β) (b : β) (v w : Space ι) :
    response r z ((g ∘ d) ⁻¹' {b}) v w =
      ∑ a, if g a = b then response r z (d ⁻¹' {a}) v w else 0 := by
  rw [← Finset.sum_filter, ← response_group]
  congr 1
  ext
  simp

/-- A finite readout on any isometry always gives positive normalized effects. -/
theorem Measures.isPOVM (h : Measures r E V M) : IsPOVM M := by
  obtain ⟨n, z, _, d, hd⟩ := h
  constructor
  · intro a
    let U := V.toContinuousLinearMap
    have he : M a = U.adjoint.comp ((event r z (d ⁻¹' {a})).comp U) := by
      refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
      rw [← hd, response_eq_inner, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [he]
    exact (event_isPositive r z _).adjoint_conj U
  · refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
    simp only [sum_apply, inner_sum, ← hd, response_sum,
      LinearIsometry.inner_map_map, one_apply_eq_self]

/-- Deterministic postprocessing keeps the encoder, erasure and physical menu fixed. -/
theorem Measures.postprocess [DecidableEq β] (h : Measures r E V M) (g : α → β) :
    Measures r E V (fun b ↦ ∑ a, if g a = b then M a else 0) := by
  obtain ⟨n, z, hz, d, hd⟩ := h
  refine ⟨n, z, hz, g ∘ d, fun b v w ↦ ?_⟩
  rw [response_fibre, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : g a = b <;> simp [h, hd]

end TDCSG.Physics.ObservationMenu

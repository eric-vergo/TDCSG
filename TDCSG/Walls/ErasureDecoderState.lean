/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureDecoder

/-!
# Entanglement fidelity as a squared projection norm

Keep the reference, lost label, decoded logical label and ancillary system
in that order. The desired reference and logical state has fixed Schmidt
weights. Its environment is unrestricted.
-/

@[expose] public noncomputable section

open scoped lp InnerProductSpace

namespace TDCSG.InfiniteErasure

variable {N : ℕ} {Label H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A common environment amplitude preserves every finite reference with
the same success probability. -/
theorem fidelity_const (v : ℓ²(Label, H)) (p : Reference) :
    fidelity (fun _ ↦ v) p = ‖v‖ ^ 2 := by
  rw [fidelity, ← Finset.sum_smul, p.sum_one, one_smul]

namespace Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coherent sum over the reference register, with square-root weights. -/
def weighted (p : Reference) (f : ℕ → E) : ℓ²(ℕ, E) :=
  ∑ j ∈ p.support, lp.single 2 j ((Real.sqrt (p.weight j) : ℂ) • f j)

theorem weighted_apply (p : Reference) (f : ℕ → E) (j : ℕ) :
    p.weighted f j = if j ∈ p.support then (Real.sqrt (p.weight j) : ℂ) • f j else 0 := by
  simp only [weighted, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]

theorem weighted_inner (p : Reference) (f g : ℕ → E) :
    ⟪p.weighted f, p.weighted g⟫_ℂ = ∑ j ∈ p.support, p.weight j • ⟪f j, g j⟫_ℂ := by
  conv_lhs => lhs; unfold weighted
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [lp.inner_single_left, weighted_apply, ite_eq_left hj, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (p.nonneg j hj),
    Complex.real_smul]

theorem norm_weighted (p : Reference) (f : ℕ → E) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ j, ‖f j‖ = t) : ‖p.weighted f‖ = t := by
  have he : ‖p.weighted f‖ ^ 2 = ∑ j ∈ p.support, ‖(Real.sqrt (p.weight j) : ℂ) • f j‖ ^ 2 := by
    simpa [weighted] using lp.norm_sum_single (p := 2) (by simp)
      (fun j ↦ (Real.sqrt (p.weight j) : ℂ) • f j) p.support
  apply (sq_eq_sq₀ (norm_nonneg _) ht).mp
  rw [he, ← one_mul (t ^ 2), ← p.sum_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h,
    mul_pow, Real.sq_sqrt (p.nonneg _ hj)]

/-- Tensor the environment with the prescribed logical output. -/
def output (j : ℕ) (η : ℓ²(Label, H)) : ℓ²(Label, ℓ²(Option ℕ, H)) :=
  ⟨fun a ↦ lp.single 2 (some j) (η a), Decoder.mem_two (by
    simpa only [lp.norm_single (by simp : (0 : ENNReal) < 2)] using
      (Decoder.hasSum_sq η).summable)⟩

omit [InnerProductSpace ℂ H] in
@[simp] theorem output_apply (j : ℕ) (η : ℓ²(Label, H)) (a : Label) :
    output j η a = lp.single 2 (some j) (η a) := rfl

omit [InnerProductSpace ℂ H] in
@[simp] theorem norm_output (j : ℕ) (η : ℓ²(Label, H)) : ‖output j η‖ = ‖η‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (Decoder.hasSum_sq (output j η)).tsum_eq, ← (Decoder.hasSum_sq η).tsum_eq]
  simp only [output_apply, lp.norm_single (by simp : (0 : ENNReal) < 2)]

theorem output_inner (j : ℕ) (η : ℓ²(Label, H)) (z : ℓ²(Label, ℓ²(Option ℕ, H))) :
    ⟪output j η, z⟫_ℂ = ⟪η, Decoder.select (some j) z⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  rw [output_apply, lp.inner_single_left]
  rfl

/-- The ideal entangled state with arbitrary environment vector. -/
def ideal (p : Reference) (η : ℓ²(Label, H)) : ℓ²(ℕ, ℓ²(Label, ℓ²(Option ℕ, H))) :=
  p.weighted fun j ↦ output j η

@[simp] theorem norm_ideal (p : Reference) (η : ℓ²(Label, H)) : ‖p.ideal η‖ = ‖η‖ :=
  p.norm_weighted _ _ (norm_nonneg _) fun j ↦ norm_output j η

theorem inner_ideal (p : Reference) (η ξ : ℓ²(Label, H)) :
    ⟪p.ideal η, p.ideal ξ⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  have he (j : ℕ) : Decoder.select (some j) (output j ξ) = ξ :=
    lp.ext (by funext a; exact lp.single_apply_self (E := fun _ ↦ H) 2 (some j) (ξ a))
  simp only [ideal, weighted_inner, output_inner, he, ← Finset.sum_smul, p.sum_one, one_smul]

end Reference

namespace Decoder

variable (D : Decoder N Label H) (e : ℕ → ℓ²(Fin N → Label, ℂ))

/-- Encode each component of the entangled reference, erase and decode. -/
def referenceState (i : Fin N) (p : Reference) : ℓ²(ℕ, ℓ²(Label, ℓ²(Option ℕ, H))) :=
  p.weighted fun j ↦ decode D i (e j)

theorem norm_referenceState (he : Orthonormal ℂ e) (i : Fin N) (p : Reference) :
    ‖referenceState D e i p‖ = 1 :=
  p.norm_weighted _ _ zero_le_one fun j ↦ ((decode D i).norm_map _).trans (he.1 j)

/-- The overlap against every ideal output is represented by the weighted
sum of correct-label amplitudes. -/
theorem inner_referenceState (i : Fin N) (p : Reference) (η : ℓ²(Label, H)) :
    ⟪p.ideal η, referenceState D e i p⟫_ℂ =
      ⟪η, ∑ j ∈ p.support, p.weight j • amplitude D e i j⟫_ℂ := by
  rw [Reference.ideal, referenceState, Reference.weighted_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : p.weight j • amplitude D e i j = (p.weight j : ℂ) • amplitude D e i j := by
    apply lp.ext
    funext a
    exact (Complex.coe_smul _ (amplitude D e i j a)).symm
  rw [Reference.output_inner, Complex.real_smul, he, inner_smul_right]
  rfl

/-- The component of the decoded state along the ideal reference and logical
output, leaving the environment unrestricted. -/
def projected (i : Fin N) (p : Reference) : ℓ²(ℕ, ℓ²(Label, ℓ²(Option ℕ, H))) :=
  p.ideal (∑ j ∈ p.support, p.weight j • amplitude D e i j)

/-- The residual is orthogonal to all target states. -/
theorem projected_orthogonal (i : Fin N) (p : Reference) (η : ℓ²(Label, H)) :
    ⟪p.ideal η, referenceState D e i p - projected D e i p⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_referenceState, projected, Reference.inner_ideal, sub_self]

/-- For a normalized encoding this is precisely the probability of projecting
the reference and logical registers onto their intended pure state. -/
theorem fidelity_eq_norm_projected_sq (i : Fin N) (p : Reference) :
    fidelity (amplitude D e i) p = ‖projected D e i p‖ ^ 2 := by
  rw [projected, Reference.norm_ideal, fidelity]

end Decoder
end TDCSG.InfiniteErasure

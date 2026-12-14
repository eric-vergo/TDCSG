/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Projection away from subgroup invariants

The same integer combination works on every complex representation.
For unitary actions the residual is the orthogonal projection.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open scoped InnerProductSpace

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Span of vectors fixed by some permitted subgroup. -/
def bad (A : Family G) (ρ : Representation ℂ G V) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ H, A.allows H ∧ ∀ h ∈ H, ρ h x = x}

variable [Fintype G] {A : Family G} {c : G → ℤ} (ρ : Representation ℂ G V)

/-- The complementary test on any representation. -/
def test (c : G → ℤ) (ρ : Representation ℂ G V) : Module.End ℂ V :=
  1 - (Fintype.card G : ℂ)⁻¹ • ∑ g, (c g⁻¹ : ℂ) • ρ g

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Unitarity after identifying the coordinates with a Hilbert space. -/
def IsUnitary (e : V ≃ₗ[ℂ] W) : Prop :=
  ∀ g x y, ⟪e (ρ g x), e (ρ g y)⟫_ℂ = ⟪e x, e y⟫_ℂ

theorem test_apply (x : V) : test c ρ x =
    x - (Fintype.card G : ℂ)⁻¹ • ∑ g, (c g⁻¹ : ℂ) • ρ g x := by
  simp [test, LinearMap.sum_apply]

theorem Certificate.sub_mem (hc : Certificate A c) (x : V) : x - test c ρ x ∈ bad A ρ := by
  rw [test_apply, sub_sub_cancel]
  apply Submodule.smul_mem
  suffices ∀ f ∈ Submodule.span ℚ {f | Fixed A f},
      (∑ g, (f g : ℂ) • ρ g x) ∈ bad A ρ by simpa using this _ hc.2.1
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨H, hH, he⟩ := hf
    refine Submodule.subset_span ⟨H, hH, fun h hh ↦ ?_⟩
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    change ρ h _ = (f (h * g) : ℂ) • ρ (h * g) x
    rw [he h hh, map_mul, map_smul]
    rfl
  | zero => simp
  | add _ _ _ _ hx hy =>
    simpa [add_smul, sum_add_distrib] using (bad A ρ).add_mem hx hy
  | smul a _ _ hx =>
    simpa [smul_sum, smul_smul] using (bad A ρ).smul_mem (a : ℂ) hx

open Classical in
theorem Certificate.sum_test (hc : Certificate A c) {H : Subgroup G} (hH : A.allows H)
    (x : V) : ∑ h : H, ρ h (test c ρ x) = 0 := by
  have he (h : H) :
      ρ h (∑ g, (c g⁻¹ : ℂ) • ρ g x) = ∑ g, (c (h * g⁻¹) : ℂ) • ρ g x := by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h.val) _ _ fun g ↦ ?_
    change ρ h _ = (c (h.val * (h.val * g)⁻¹) : ℂ) • ρ (h.val * g) x
    rw [hc.1 h.val, mul_inv_rev, inv_mul_cancel_right, map_mul, map_smul]
    rfl
  simp only [test_apply, map_sub, map_smul, he, sum_sub_distrib, ← smul_sum]
  rw [sum_comm (f := fun h : H ↦ fun g : G ↦ (c (h * g⁻¹) : ℂ) • ρ g x)]
  simp only [← sum_smul, ← Int.cast_sum, hc.2.2 H hH, H.inv_mem_iff, Int.cast_natCast,
    apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero, ite_smul, zero_smul, ← sum_filter]
  rw [sum_subtype _ (p := fun g ↦ g ∈ H) (by simp), ← smul_sum,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

variable [FiniteDimensional ℂ W] {e : V ≃ₗ[ℂ] W}

/-- The test equals orthogonal projection away from the fixed-vector span. -/
theorem Certificate.projection (hc : Certificate A c) (hu : IsUnitary ρ e) (x : V) :
    e (test c ρ x) = ((bad A ρ).map e.toLinearMap)ᗮ.starProjection (e x) := by
  classical
  rw [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨_, hc.sub_mem ρ x, map_sub e _ _⟩ ?_
  rw [sub_sub_cancel]
  rintro _ ⟨z, hz, rfl⟩
  change ⟪e (test c ρ x), e z⟫_ℂ = 0
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨H, hH, he⟩ := hz
    have h (g : H) : ⟪e (ρ g (test c ρ x)), e z⟫_ℂ = ⟪e (test c ρ x), e z⟫_ℂ := by
      simpa only [he _ g.property] using hu g (test c ρ x) z
    have hs := sum_congr (s₁ := univ) rfl (fun g _ ↦ h g)
    rw [← sum_inner, ← map_sum, hc.sum_test ρ hH, map_zero, inner_zero_left,
      sum_const, card_univ, nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  | zero => simp
  | add _ _ _ _ hx hy => simp [map_add, inner_add_right, hx, hy]
  | smul a _ _ hx => simp [inner_smul_right, hx]

/-- All vectors in the bad space are killed. -/
theorem Certificate.kill (hc : Certificate A c) (hu : IsUnitary ρ e) {x : V}
    (hx : x ∈ bad A ρ) : test c ρ x = 0 := by
  apply e.injective
  rw [hc.projection ρ hu, Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, Submodule.starProjection_eq_self_iff.mpr
      (show e x ∈ (bad A ρ).map e.toLinearMap from ⟨_, hx, rfl⟩), sub_self, map_zero]

/-- The residual never increases length. -/
theorem Certificate.norm_le (hc : Certificate A c) (hu : IsUnitary ρ e) (x : V) :
    ‖e (test c ρ x)‖ ≤ ‖e x‖ := by
  rw [hc.projection ρ hu]
  exact Submodule.norm_starProjection_apply_le _ _

end

end TDCSG.Tensor.Laminar.Power

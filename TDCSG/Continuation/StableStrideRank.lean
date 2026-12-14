/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideAction
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The maximal extension of the regular action

No positivity, normality or rank hypothesis is placed on the competitors.
At each stride every extension factors through the uniform lift by a
projection. Matching even one of its ranks forces equality there.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace TDCSG.Continuation.StableStride

variable {R : Type*} [CommRing R] [Finite R] {B : R →* End ℂ (Space R)}

omit [Finite R] in
theorem Extends.diagonal (h : Extends B) (χ : MulChar R ℂ) (n : R) :
    B n (wave χ) = B n (wave χ) 1 • wave χ := by
  funext u
  have he : translate u (B n (wave χ)) = χ ↑u • B n (wave χ) := by
    rw [← h u, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, h u,
      translate_wave, map_smul]
  have hv := congrFun he 1
  change B n (wave χ) (1 * u) = χ ↑u * B n (wave χ) 1 at hv
  rw [one_mul, mul_comm] at hv
  exact hv

omit [Finite R] in
/-- The scalar representation on the line of one unit character. -/
def Extends.eigen (h : Extends B) (χ : MulChar R ℂ) : R →* ℂ where
  toFun n := B n (wave χ) 1
  map_one' := by rw [map_one]; exact (congrArg χ Units.val_one).trans (map_one χ)
  map_mul' n m := by
    rw [map_mul, mul_apply_eq_comp, h.diagonal χ m, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm]
    simp [wave]

omit [Finite R] in
theorem Extends.eigen_unit (h : Extends B) (χ : MulChar R ℂ) (u : Rˣ) :
    h.eigen χ ↑u = χ ↑u := by
  change B u (wave χ) 1 = _
  rw [h u]
  change χ ↑(1 * u) = _
  rw [one_mul]

theorem Extends.fixed (h : Extends B) (χ : MulChar R ℂ) (n : R)
    (hn : h.eigen χ n ≠ 0) : h.eigen χ (stable n) = 1 := by
  have he : h.eigen χ (stable n) ≠ 0 := by
    rw [stable, map_pow]
    exact pow_ne_zero _ hn
  exact mul_left_cancel₀ he (by rw [← map_mul, stable_sq, mul_one])

theorem Extends.survives (h : Extends B) (χ : MulChar R ℂ) (n : R)
    (hn : h.eigen χ n ≠ 0) : Survives χ n := by
  intro u hu
  rw [← h.eigen_unit, ← mul_one (h.eigen χ ↑u), ← h.fixed χ n hn, ← map_mul,
    (mem_hidden n u).mp hu]

theorem Extends.eigen_eq (h : Extends B) (χ : MulChar R ℂ) (n : R)
    (hn : h.eigen χ n ≠ 0) : h.eigen χ n = coefficient χ n := by
  rw [coefficient_of_lift χ (h.survives χ n hn) _ (lift_spec n), ← h.eigen_unit]
  apply mul_right_cancel₀ (show h.eigen χ (stable n) ≠ 0 by rw [h.fixed χ n hn]; exact one_ne_zero)
  rw [← map_mul, ← map_mul, lift_spec]

/-- Every competing operator is the prescribed one followed by an idempotent. -/
theorem Extends.factor (h : Extends B) (n : R) : B (stable n) * action R n = B n := by
  apply LinearMap.ext_on_range (span_wave R)
  intro χ
  rw [mul_apply_eq_comp, action_wave, map_smul, h.diagonal χ (stable n), h.diagonal χ n,
    smul_smul]
  change (coefficient χ n * h.eigen χ (stable n)) • wave χ = h.eigen χ n • wave χ
  by_cases hn : h.eigen χ n = 0
  · rw [stable, map_pow, hn, zero_pow (depth_pos R).ne', mul_zero]
  rw [h.fixed χ n hn, mul_one, h.eigen_eq χ n hn]

theorem Extends.factor' (h : Extends B) (n : R) : action R n * B (stable n) = B n := by
  refine Eq.trans ?_ (h.factor n)
  apply LinearMap.ext_on_range (span_wave R)
  intro χ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h.diagonal, action_wave, map_smul, map_smul,
    h.diagonal, action_wave, smul_comm]
  simp [wave]

theorem Extends.range_le (h : Extends B) (n : R) :
    range (B n) ≤ range (action R n) := by
  rw [← h.factor' n]
  exact range_comp_le_range _ _

theorem Extends.rank_le (h : Extends B) (n : R) :
    finrank ℂ (range (B n)) ≤ finrank ℂ (range (action R n)) :=
  Submodule.finrank_mono (h.range_le n)

/-- Equality at a single stride already identifies its entire operator. -/
theorem Extends.rank_eq_iff (h : Extends B) (n : R) :
    finrank ℂ (range (B n)) = finrank ℂ (range (action R n)) ↔ B n = action R n := by
  refine ⟨fun he ↦ ?_, fun he ↦ by rw [he]⟩
  have hr := Submodule.eq_of_le_of_finrank_le (h.range_le n) he.ge
  have hp : B (stable n) * B n = B n := by
    conv_lhs => rhs; rw [← h.factor n]
    rw [← mul_assoc, ← map_mul, stable_sq, h.factor]
  apply LinearMap.ext
  intro f
  obtain ⟨g, hg⟩ := show action R n f ∈ range (B n) from hr.symm ▸ mem_range_self _ _
  conv_lhs => rw [← h.factor n, mul_apply_eq_comp, ← hg, ← mul_apply_eq_comp, hp]
  exact hg

/-- The uniform lift uniquely maximizes every rank simultaneously. -/
theorem unique_maximal (R : Type*) [CommRing R] [Finite R] :
    ∃! A : R →* End ℂ (Space R), Extends A ∧
      ∀ B : R →* End ℂ (Space R), Extends B → ∀ n,
        finrank ℂ (range (B n)) ≤ finrank ℂ (range (A n)) := by
  refine ⟨action R, ⟨action_extends R, fun _ h ↦ h.rank_le⟩, ?_⟩
  rintro B ⟨h, hmax⟩
  exact MonoidHom.ext fun n ↦ (h.rank_eq_iff n).mp
    (le_antisymm (h.rank_le n) (hmax _ (action_extends R) n))

/-- The exact number of distinguishable restrictions of unit strides. -/
theorem action_rank (n : R) :
    finrank ℂ (range (action R n)) = Nat.card (Rˣ ⧸ hidden n) := by
  classical
  let H := (MulChar.subgroupOrderIsoSubgroupMulChar R ℂ (hidden n)).ofDual
  let v : H → Space R := fun χ ↦ wave χ.val
  have hspan : range (action R n) = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rw [range_eq_map, ← span_wave R, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨χ, rfl⟩, rfl⟩
      rw [action_wave]
      by_cases h : χ ∈ H
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩)
      have he : ¬Survives χ n := fun hχ ↦ h (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mpr hχ)
      rw [coefficient, ite_eq_right he, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨χ, rfl⟩
      have hs : Survives χ.val n := MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.property
      have hn : χ.val ↑(lift n) ≠ 0 := by simpa using (χ.val.toUnitHom (lift n)).ne_zero
      apply (Submodule.smul_mem_iff _ hn).mp
      exact ⟨wave χ.val, by rw [action_wave, coefficient, ite_eq_left hs]⟩
  let := Fintype.ofFinite H
  have hi : LinearIndependent ℂ v := (wave_independent R).comp Subtype.val Subtype.val_injective
  rw [hspan, finrank_span_eq_card hi, ← Nat.card_eq_fintype_card]
  exact MulChar.card_subgroupOrderIsoSubgroupMulChar

end TDCSG.Continuation.StableStride

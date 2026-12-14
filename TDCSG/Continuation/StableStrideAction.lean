/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Composing the conditional uniform lifts

The sample space of lifts is a coset. Translation by a hidden unit reindexes
that sample space, annihilating any character nontrivial on the hidden group.
-/

@[expose] public section

noncomputable section

open Module

namespace TDCSG.Continuation.StableStride

variable {R : Type*} [CommRing R] [Finite R]

/-- Observables on the unit strides. -/
abbrev Space (R : Type*) [CommRing R] := Rˣ → ℂ

/-- Pull an observable back along multiplication by a unit. -/
def translate (u : Rˣ) : End ℂ (Space R) where
  toFun f x := f (x * u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The measured regular action is prescribed on all units. -/
def Extends (B : R →* End ℂ (Space R)) : Prop := ∀ u : Rˣ, B u = translate u

/-- A character restricted to the observed register. -/
def wave (χ : MulChar R ℂ) : Space R := fun u ↦ χ ↑u

omit [Finite R] in
theorem translate_wave (u : Rˣ) (χ : MulChar R ℂ) :
    translate u (wave χ) = χ ↑u • wave χ := by
  funext x
  change χ ↑(x * u) = χ ↑u * χ ↑x
  rw [Units.val_mul, map_mul, mul_comm]

omit [Finite R] in
theorem wave_independent (R : Type*) [CommRing R] : LinearIndependent ℂ (wave (R := R)) := by
  let g : MulChar R ℂ → Rˣ →* ℂ := fun χ ↦ (Units.coeHom ℂ).comp χ.toUnitHom
  have hg : Function.Injective g := fun _ _ h ↦ MulChar.ext fun u ↦ DFunLike.congr_fun h u
  convert (linearIndependent_monoidHom Rˣ ℂ).comp g hg using 1
  funext χ u
  exact (MulChar.coe_toUnitHom χ u).symm

theorem span_wave (R : Type*) [CommRing R] [Finite R] :
    Submodule.span ℂ (Set.range (wave (R := R))) = ⊤ := by
  let := Fintype.ofFinite Rˣ
  let := Fintype.ofFinite (MulChar R ℂ)
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (wave_independent R), finrank_pi, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]

/-- Average the pullbacks by the full coset of allowed lifts. -/
def average (n : R) : End ℂ (Space R) :=
  letI := Fintype.ofFinite (hidden n)
  (Fintype.card (hidden n) : ℂ)⁻¹ • ∑ u : hidden n, translate (lift n * u.val)

open scoped Classical in
/-- Each line keeps its unit phase or is killed. -/
def coefficient (χ : MulChar R ℂ) (n : R) : ℂ :=
  if Survives χ n then χ ↑(lift n) else 0

theorem coefficient_of_lift (χ : MulChar R ℂ) {n : R} (h : Survives χ n)
    (u : Rˣ) (hu : ↑u * stable n = n * stable n) : coefficient χ n = χ ↑u := by
  rw [coefficient, ite_eq_left h]
  exact h.eq _ _ ((lift_spec n).trans hu.symm)

theorem coefficient_unit (χ : MulChar R ℂ) (u : Rˣ) : coefficient χ ↑u = χ ↑u := by
  refine coefficient_of_lift χ ?_ u rfl
  intro v hv
  rw [mem_hidden, stable_unit, mul_one] at hv
  rw [hv, map_one]

theorem coefficient_mul (χ : MulChar R ℂ) (n m : R) :
    coefficient χ (n * m) = coefficient χ n * coefficient χ m := by
  by_cases h : Survives χ (n * m)
  · obtain ⟨hn, hm⟩ := (survives_mul _ _ _).mp h
    rw [coefficient_of_lift χ h (lift n * lift m), Units.val_mul, map_mul,
      coefficient_of_lift χ hn _ (lift_spec n), coefficient_of_lift χ hm _ (lift_spec m)]
    rw [Units.val_mul, stable_mul, mul_mul_mul_comm, lift_spec, lift_spec, mul_mul_mul_comm]
  rw [coefficient, ite_eq_right h]
  rw [survives_mul] at h
  rcases not_and_or.mp h with hn | hm
  · rw [coefficient, ite_eq_right hn, zero_mul]
  · simp [coefficient, hm]

theorem average_wave (n : R) (χ : MulChar R ℂ) :
    average n (wave χ) = coefficient χ n • wave χ := by
  let := Fintype.ofFinite (hidden n)
  have hc : (Fintype.card (hidden n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, translate_wave, Units.val_mul,
    map_mul, ← Finset.sum_smul, ← Finset.mul_sum, smul_smul]
  by_cases h : Survives χ n
  · have hu (u : hidden n) : χ ↑u.val = 1 := h _ u.property
    simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, coefficient,
      ite_eq_left h]
    rw [mul_left_comm, inv_mul_cancel₀ hc, mul_one]
  rw [coefficient, ite_eq_right h]
  unfold Survives at h
  push Not at h
  obtain ⟨u, hu, hχ⟩ := h
  let S := ∑ v : hidden n, χ ↑v.val
  have he : χ ↑u * S = 1 * S := by
    rw [one_mul]
    unfold S
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : hidden n)) _ _ fun v ↦ ?_
    change χ ↑u * χ ↑v.val = χ ↑(u * v.val)
    rw [Units.val_mul, map_mul]
  have hz : S = 0 := by_contra fun h ↦ hχ (mul_right_cancel₀ h he)
  unfold S at hz
  rw [hz, mul_zero, mul_zero]

theorem average_unit (u : Rˣ) : average ↑u = translate u := by
  apply LinearMap.ext_on_range (span_wave R)
  intro χ
  rw [average_wave, coefficient_unit, translate_wave]

/-- The representation of all strides by conditional uniform lifting. -/
def action (R : Type*) [CommRing R] [Finite R] : R →* End ℂ (Space R) where
  toFun := average
  map_one' := by
    rw [← Units.val_one (α := R), average_unit]
    ext f x
    change f (x * 1) = f x
    rw [mul_one]
  map_mul' n m := by
    apply LinearMap.ext_on_range (span_wave R)
    intro χ
    rw [average_wave, mul_apply_eq_comp, average_wave, map_smul, average_wave, smul_smul,
      coefficient_mul, mul_comm (coefficient χ n)]

theorem action_extends (R : Type*) [CommRing R] [Finite R] : Extends (action R) := average_unit

theorem action_wave (n : R) (χ : MulChar R ℂ) :
    action R n (wave χ) = coefficient χ n • wave χ := average_wave n χ

theorem action_apply (n : R) (f : Space R) (x : Rˣ) :
    action R n f x = letI := Fintype.ofFinite (hidden n)
      (Fintype.card (hidden n) : ℂ)⁻¹ * ∑ u : hidden n, f (x * (lift n * u.val)) := by
  simp only [action, MonoidHom.coe_mk, OneHom.coe_mk, average, LinearMap.smul_apply,
    LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rfl

end TDCSG.Continuation.StableStride

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideRank

/-!
# Exact endpoint tests

At the first stationary image, and at every later image, the observed endpoint
condition selects the whole coset. For a representation the row at one suffices.
Its masses may even be complex.
-/

@[expose] public section

noncomputable section

open Module

namespace TDCSG.Continuation.StableStride

variable {R : Type*} [CommRing R] [Finite R] {B : R →* End ℂ (Space R)}

/-- The two consecutive power images at a proposed observation depth agree. -/
def Stationary (n : R) (k : ℕ) : Prop :=
  Set.range (fun x ↦ n ^ k * x) = Set.range (fun x ↦ n ^ (k + 1) * x)

theorem stationary_iff (n : R) (k : ℕ) : Stationary n k ↔ stable n * n ^ k = n ^ k := by
  constructor
  · intro h
    have hm : n ^ k ∈ Set.range (fun x ↦ n ^ (k + 1) * x) := by
      rw [← show Set.range _ = _ from h]
      exact ⟨1, mul_one _⟩
    obtain ⟨b, hb⟩ := hm
    change n ^ (k + 1) * b = n ^ k at hb
    rw [pow_succ, mul_assoc, mul_comm] at hb
    have he (j : ℕ) : (n * b) ^ j * n ^ k = n ^ k := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, hb]
    have hv : stable (n * b) * n ^ k = n ^ k := he _
    rw [stable_mul, mul_assoc] at hv
    conv_lhs => rhs; rw [← hv]
    rw [← mul_assoc, stable_sq, hv]
  intro h
  have hl : ↑(lift n) * n ^ k = n * n ^ k := by
    conv_lhs => rhs; rw [← h]
    rw [← mul_assoc, lift_spec, mul_assoc, h]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨↑(lift n)⁻¹ * x, ?_⟩
    dsimp only
    rw [pow_succ', ← hl, mul_comm (↑(lift n) : R), mul_assoc, ← mul_assoc (↑(lift n) : R),
      Units.mul_inv, one_mul]
  rintro ⟨x, rfl⟩
  exact ⟨n * x, by dsimp only; rw [pow_succ, mul_assoc]⟩

theorem Stationary.image_eq {n : R} {k : ℕ} (h : Stationary n k) :
    image n = Set.range (fun x ↦ n ^ k * x) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have he : stable n ∈ Set.range (fun x ↦ n ^ (depth R + k) * x) := by
      rw [← StableStride.image_eq n (Nat.le_add_right _ _)]
      exact ⟨1, mul_one _⟩
    obtain ⟨b, hb⟩ := he
    change n ^ (depth R + k) * b = stable n at hb
    rw [pow_add, mul_comm (n ^ depth R), mul_assoc] at hb
    exact ⟨n ^ depth R * b * x, by dsimp only; rw [← mul_assoc, hb]⟩
  rintro ⟨x, rfl⟩
  exact ⟨n ^ k * x, by dsimp only; rw [← mul_assoc, (stationary_iff _ _).mp h]⟩

/-- At a stationary depth the test compares restrictions on the eventual image. -/
theorem Stationary.test {n : R} {k : ℕ} (h : Stationary n k) (u : Rˣ) :
    ↑u * n ^ k = n ^ (k + 1) ↔ ↑u * stable n = n * stable n := by
  rw [pow_succ']
  constructor
  · intro he
    obtain ⟨x, hx⟩ := show stable n ∈ Set.range (fun x ↦ n ^ k * x) from
      h.image_eq ▸ (show stable n ∈ image n from ⟨1, mul_one _⟩)
    change n ^ k * x = stable n at hx
    rw [← hx, ← mul_assoc, he, mul_assoc]
  intro he
  have hs := (stationary_iff _ _).mp h
  conv_lhs => rhs; rw [← hs]
  rw [← mul_assoc, he, mul_assoc, hs]

/-- No endpoint is feasible before the first stationary image. -/
theorem endpoint_exists_iff (n : R) (k : ℕ) :
    (∃ u : Rˣ, ↑u * n ^ k = n ^ (k + 1)) ↔ Stationary n k := by
  refine ⟨?_, fun h ↦ ⟨lift n, (h.test _).mpr (lift_spec n)⟩⟩
  rintro ⟨u, hu⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨↑u⁻¹ * x, ?_⟩
    dsimp only
    rw [← hu, mul_comm (↑u : R), mul_assoc, ← mul_assoc (↑u : R), Units.mul_inv, one_mul]
  rintro ⟨x, rfl⟩
  exact ⟨n * x, by dsimp only; rw [pow_succ, mul_assoc]⟩

/-- Row one is supported on legal lifts and has total mass one, expressed by
testing observables that are constant on that support. -/
def Local (T : End ℂ (Space R)) (n : R) : Prop :=
  ∀ (f : Space R) (c : ℂ), (∀ u : Rˣ, ↑u * stable n = n * stable n → f u = c) → T f 1 = c

theorem action_local (n : R) : Local (action R n) n := by
  intro f c hf
  let := Fintype.ofFinite (hidden n)
  have hc : (Fintype.card (hidden n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hu (u : hidden n) : f (lift n * u.val) = c := by
    apply hf
    rw [Units.val_mul, mul_assoc, (mem_hidden n _).mp u.property, lift_spec]
  rw [action_apply]
  simp only [one_mul, hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

/-- Support and row sum at input one identify the entire operator, without positivity. -/
theorem Extends.local_iff (h : Extends B) (n : R) :
    Local (B n) n ↔ B n = action R n := by
  refine ⟨fun hl ↦ ?_, fun he ↦ he.symm ▸ action_local n⟩
  apply LinearMap.ext_on_range (span_wave R)
  intro χ
  rw [h.diagonal, action_wave]
  by_cases hs : Survives χ n
  · have he := hl (wave χ) (coefficient χ n)
      (fun u hu ↦ (coefficient_of_lift χ hs u hu).symm)
    rw [he]
  have hz : B n (wave χ) 1 = 0 := by_contra fun hn ↦ hs (h.survives χ n hn)
  rw [hz, coefficient, ite_eq_right hs]

end TDCSG.Continuation.StableStride

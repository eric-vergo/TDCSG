/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideReading
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Unknown modulus in one weighted spectrum

Even for arbitrary extensions, equality at different moduli requires
doubling an odd modulus. For the maximal extension this always works.
-/

@[expose] public section

noncomputable section

open Module

namespace TDCSG.Continuation.StableStride

variable {R : Type*} [CommRing R] [Finite R] {A : R →* End ℂ (Space R)}

omit [Finite R] in
theorem Extends.faithful (h : Extends A) (u : Rˣ) (hu : A ↑u = 1) : ↑u = (1 : R) := by
  classical
  let f : Space R := fun x ↦ if x = 1 then 1 else 0
  rw [h u] at hu
  have he : f (1 * u) = f 1 := congrArg (fun T : End ℂ (Space R) ↦ T f 1) hu
  simpa [f] using he

/-- An invisible additive offset vanishes after multiplication by two.
An even invisible offset already vanishes. -/
theorem Extends.offset (h : Extends A) (x : R) (hx : A (1 + x) = 1) :
    2 * x = 0 ∧ (2 ∣ x → x = 0) := by
  let n := 1 + x
  have hs : A (stable n) = 1 := by rw [stable, map_pow, show A n = 1 from hx, one_pow]
  have hu (u : Rˣ) (hu : ↑u * stable n = stable n) : ↑u = (1 : R) := by
    apply h.faithful
    have he := congrArg A hu
    rwa [map_mul, hs, mul_one] at he
  have hl := h.faithful (lift n) (by
    have he := congrArg A (lift_spec n)
    rwa [map_mul, map_mul, hs, show A n = 1 from hx, mul_one, one_mul] at he)
  have hg := lift_spec n
  rw [hl, one_mul, show n = 1 + x from rfl, add_mul, one_mul] at hg
  have hz : x * stable n = 0 := (add_eq_left.mp hg.symm)
  let u : Rˣ := ⟨2 * stable n - 1, 2 * stable n - 1,
    by linear_combination 4 * stable_sq n, by linear_combination 4 * stable_sq n⟩
  have hv : 2 * stable n - 1 = 1 := hu u (by
    change (2 * stable n - 1) * stable n = _
    linear_combination 2 * stable_sq n)
  constructor
  · linear_combination 2 * hz - x * hv
  rintro ⟨a, ha⟩
  linear_combination hz - a * hv + (1 - stable n) * ha

variable {N M : ℕ} [NeZero N] [NeZero M]
  {B : ZMod N →* End ℂ (Space (ZMod N))} {D : ZMod M →* End ℂ (Space (ZMod M))}
  {q : ℚ}

/-- A larger modulus with no new spectral values must double an odd modulus. -/
theorem level_constraint (h : Extends B) (g : Extends D) (hq : 0 < q) (hq' : q < 1)
    (hlt : M < N) (he : spectrum ℂ (weighted B q) ⊆ spectrum ℂ (weighted D q)) :
    N = 2 * M ∧ Odd M := by
  rw [h.spectrum_eq hq hq', g.spectrum_eq hq hq'] at he
  have hid : B (1 + M) = 1 := by
    apply LinearMap.ext_on_range (span_wave (ZMod N))
    intro χ
    obtain ⟨ψ, hψ⟩ := he (Set.mem_range_self χ)
    have hv := (h.reading_eq_iff g hq hq' χ ψ).mp hψ.symm (1 + M)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_one, ZMod.natCast_self, add_zero,
      map_one] at hv
    rw [h.diagonal]
    change h.eigen χ (1 + M) • wave χ = wave χ
    rw [hv, one_smul]
  obtain ⟨h₂, h₁⟩ := h.offset M hid
  have hd : N ∣ 2 * M := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h₂)
  refine ⟨(Nat.eq_of_dvd_of_lt_two_mul (by have := NeZero.pos M; omega) hd (by omega)).symm,
    Nat.not_even_iff_odd.mp ?_⟩
  intro hm
  obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hm
  have hn := h₁ ⟨j, by rw [hj, Nat.cast_mul, Nat.cast_ofNat]⟩
  exact hlt.not_ge (Nat.le_of_dvd (NeZero.pos M) ((ZMod.natCast_eq_zero_iff _ _).mp hn))

private theorem character_card (N : ℕ) [NeZero N] :
    Nat.card (DirichletCharacter ℂ N) = N.totient := by
  rw [DirichletCharacter, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private theorem doubled_surjective (h : M ∣ N) (he : N = 2 * M) (ho : Odd M) :
    Function.Surjective (DirichletCharacter.changeLevel (R := ℂ) h) := by
  let := Fintype.ofFinite (DirichletCharacter ℂ M)
  let := Fintype.ofFinite (DirichletCharacter ℂ N)
  suffices Function.Bijective (DirichletCharacter.changeLevel (R := ℂ) h) from this.2
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, character_card, character_card]
  refine ⟨DirichletCharacter.changeLevel_injective h, ?_⟩
  rw [he, Nat.totient_mul
      (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul]

theorem action_eigen (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (action_extends (ZMod N)).eigen χ n = χ.primitiveCharacter n := by
  change action (ZMod N) n (wave χ) 1 = _
  rw [primitive_wave]
  simp [wave]

/-- With the geometric normalization, odd doubling is the exact ambiguity
for the maximal extension, even when no eigenvectors are supplied. -/
theorem maximal_spectrum_iff (hq : 0 < q) (hq' : q < 1) (hlt : M < N) :
    spectrum ℂ (weighted (action (ZMod N)) q) = spectrum ℂ (weighted (action (ZMod M)) q) ↔
      N = 2 * M ∧ Odd M := by
  refine ⟨fun he ↦ level_constraint (action_extends _) (action_extends _) hq hq' hlt he.le, ?_⟩
  rintro ⟨he, ho⟩
  have hd : M ∣ N := by rw [he]; exact dvd_mul_left _ _
  have hv (χ : DirichletCharacter ℂ M) :
      (action_extends (ZMod N)).reading q (χ.changeLevel hd) =
        (action_extends (ZMod M)).reading q χ := by
    apply ((action_extends _).reading_eq_iff (action_extends _) hq hq' _ _).mpr
    intro n
    rw [action_eigen, action_eigen]
    simpa only [Int.cast_natCast] using
      DirichletCharacter.primitiveCharacter_changeLevel_apply hd χ (n : ℤ)
  rw [(action_extends _).spectrum_eq hq hq', (action_extends _).spectrum_eq hq hq']
  ext z
  constructor
  · rintro ⟨ψ, rfl⟩
    obtain ⟨χ, rfl⟩ := doubled_surjective hd he ho ψ
    exact ⟨χ, (hv χ).symm⟩
  rintro ⟨χ, rfl⟩
  exact ⟨_, hv χ⟩

end TDCSG.Continuation.StableStride

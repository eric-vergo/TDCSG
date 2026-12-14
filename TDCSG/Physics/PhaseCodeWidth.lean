/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseCodeSpace
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Smallest multiplicity of a unit character

Counting characters produces a primitive character at each prime power
other than two. Coprime conductors multiply. At twice an odd modulus
all characters descend, and some descend no further.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.PhaseSector

namespace TDCSG.Physics.PhaseCode

open DirichletCharacter

variable {q : ℕ} [NeZero q]

theorem card_labels (q : ℕ) [NeZero q] : Fintype.card (Label q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

private theorem local_primitive {p : ℕ} (hp : p.Prime) (n : ℕ)
    (h : p ^ (n + 1) % 4 ≠ 2) : ∃ ψ : Label (p ^ (n + 1)), ψ.conductor = p ^ (n + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt : (p ^ n).totient < (p ^ (n + 1)).totient := by
    rw [Nat.totient_prime_pow_succ hp]
    cases n with
    | zero =>
      have h2 := hp.two_le
      simp only [zero_add, pow_one] at h
      simp only [pow_zero, one_mul, Nat.totient_one]
      omega
    | succ m =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_right_comm]
      exact lt_mul_of_one_lt_right (Nat.mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega))
        hp.one_lt
  by_contra! he
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hs : Function.Surjective (changeLevel (R := ℂ) hd) := by
    intro ψ
    obtain ⟨k, hk, hψ⟩ := (Nat.dvd_prime_pow hp).mp ψ.conductor_dvd_level
    have hk' : k ≤ n := by
      have hne : k ≠ n + 1 := fun h' ↦ he ψ (h' ▸ hψ)
      omega
    have hdiv : ψ.conductor ∣ p ^ n := hψ ▸ pow_dvd_pow p hk'
    obtain ⟨_, χ, hχ⟩ := (ψ.mem_conductorSet_iff_conductor_dvd hd).mpr hdiv
    exact ⟨χ, hχ.symm⟩
  apply hlt.not_ge
  rw [← card_labels, ← card_labels]
  exact Fintype.card_le_of_surjective _ hs

omit [NeZero q] in
private theorem conductor_left {χ ψ : Label q} (h : χ.conductor.Coprime ψ.conductor) :
    χ.conductor ∣ (χ * ψ).conductor := by
  apply h.dvd_of_dvd_mul_right
  have hd := (conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹).trans (Nat.lcm_dvd_mul _ _)
  rwa [mul_inv_cancel_right, conductor_inv] at hd

private theorem primitive_mul_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a.Coprime b) {χ : Label a} {ψ : Label b}
    (hχ : χ.conductor = a) (hψ : ψ.conductor = b) :
    ∃ θ : Label (a * b), θ.conductor = a * b := by
  let α := changeLevel (dvd_mul_right a b) χ
  let β := changeLevel (dvd_mul_left b a) ψ
  have ha : α.conductor = a := (conductor_changeLevel χ _).trans hχ
  have hb : β.conductor = b := (conductor_changeLevel ψ _).trans hψ
  have h : α.conductor.Coprime β.conductor := by rwa [ha, hb]
  refine ⟨α * β, dvd_antisymm (conductor_dvd_level _) (hab.mul_dvd_of_dvd_of_dvd ?_ ?_)⟩
  · simpa only [ha] using conductor_left h
  · rw [mul_comm α]
    simpa only [hb] using conductor_left h.symm

private theorem factor_mod_four {a b : ℕ} (hab : a.Coprime b) (h : a * b % 4 ≠ 2) :
    a % 4 ≠ 2 := by
  intro ha
  obtain ⟨k, hk⟩ := Nat.coprime_two_left.mp (hab.of_dvd_left (show 2 ∣ a by omega))
  rw [← Nat.mod_mul_mod, ha, hk] at h
  omega

/-- A primitive character exists at every positive level other than twice an odd number. -/
theorem primitive_of_mod_four (q : ℕ) (h : q % 4 ≠ 2) :
    ∃ ψ : Label q, ψ.conductor = q := by
  revert h
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact local_primitive hp m
  | zero => exact fun _ ↦ ⟨1, conductor_eq_zero_iff_level_eq_zero.mpr rfl⟩
  | one => exact fun _ ↦ ⟨1, isPrimitive_one_level_one⟩
  | coprime a b ha hb hab ia ib =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    intro h
    obtain ⟨χ, hχ⟩ := ia (factor_mod_four hab h)
    obtain ⟨ψ, hψ⟩ := ib (factor_mod_four hab.symm (by rwa [mul_comm]))
    exact primitive_mul_coprime hab hχ hψ

theorem width_pos (ψ : Label q) : 0 < width ψ := by
  have hh := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) ψ.conductor_dvd_level)
    (Nat.pos_of_ne_zero ψ.conductor_ne_zero)
  exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hh.ne'⟩⟩

private theorem double_odd (m : ℕ) (hm : Odd m) :
    (∀ ψ : Label (2 * m), 2 ≤ width ψ) ∧ ∃ ψ : Label (2 * m), width ψ = 2 := by
  have : NeZero m := ⟨by obtain ⟨k, hk⟩ := hm; omega⟩
  have hd := dvd_mul_left m 2
  have hc : Fintype.card (Label m) = Fintype.card (Label (2 * m)) := by
    rw [card_labels, card_labels, Nat.totient_mul (Nat.coprime_two_left.mpr hm),
      Nat.totient_two, one_mul]
  have hs := ((Fintype.bijective_iff_injective_and_card (changeLevel (R := ℂ) hd)).mpr
    ⟨changeLevel_injective hd, hc⟩).2
  have h2 : (Nat.divisors 2).card = 2 := by simp [Nat.prime_two.divisors]
  constructor
  · intro ψ
    obtain ⟨χ, rfl⟩ := hs ψ
    rw [width, conductor_changeLevel]
    have hd' := χ.conductor_dvd_level.trans hd
    have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hd')
      (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    have he : 2 ∣ 2 * m / χ.conductor := by
      rw [Nat.dvd_div_iff_mul_dvd hd', mul_comm]
      exact Nat.mul_dvd_mul_left _ χ.conductor_dvd_level
    exact h2.ge.trans (Finset.card_le_card (Nat.divisors_subset_of_dvd hpos.ne' he))
  · have h : m % 4 ≠ 2 := by obtain ⟨k, hk⟩ := hm; omega
    obtain ⟨χ, hχ⟩ := primitive_of_mod_four m h
    refine ⟨changeLevel hd χ, ?_⟩
    rw [width, conductor_changeLevel, hχ, Nat.mul_div_cancel _ (NeZero.pos m)]
    exact h2

/-- Smallest available sector, including moduli one and two. -/
theorem minimum_width (q : ℕ) [NeZero q] :
    IsLeast (Set.range (width (q := q))) (if q % 4 = 2 then 2 else 1) := by
  split_ifs with h
  · obtain ⟨m, hm, he⟩ : ∃ m : ℕ, Odd m ∧ q = 2 * m :=
      ⟨q / 2, ⟨q / 4, by omega⟩, by omega⟩
    subst q
    obtain ⟨h₁, h₂⟩ := double_odd m hm
    exact ⟨h₂, by rintro _ ⟨ψ, rfl⟩; exact h₁ ψ⟩
  · obtain ⟨ψ, hψ⟩ := primitive_of_mod_four q h
    refine ⟨⟨ψ, ?_⟩, by rintro _ ⟨φ, rfl⟩; exact width_pos φ⟩
    simp [width, hψ, Nat.div_self (NeZero.pos q)]

end TDCSG.Physics.PhaseCode

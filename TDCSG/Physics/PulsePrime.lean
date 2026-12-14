/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PulseMatrix
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Zolotarev's lemma for the delay determinant

Multiply the labels in a Vandermonde product by the stride. Comparing
its two evaluations gives the sign modulo the prime. At odd primes the
two possible signs are distinct in the field.
-/

@[expose] public section

open Finset Equiv

namespace TDCSG.Physics.Pulse

variable {p : ℕ} [Fact p.Prime] {s : ZMod p → Prop}

private lemma pairs (hp : 2 < p) :
    ∑ j : Fin p, (Iio j).card = p * (p / 2) := by
  have ho := (@Fact.out p.Prime).odd_of_ne_two hp.ne'
  simp only [Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i)]
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [sum_range_id_mul_two, mul_assoc, show p - 1 = p / 2 * 2 by
    obtain ⟨m, hm⟩ := ho
    omega]

private lemma sign_cast (hp : 2 < p) (u : (ZMod p)ˣ) :
    ((Perm.sign (Units.mulLeft u) : ℤ) : ZMod p) = (u : ZMod p) ^ (p / 2) := by
  let e : ZMod p ≃ Fin p := Fintype.equivFinOfCardEq (ZMod.card p)
  let σ := e.permCongr (Units.mulLeft u)
  let f (i j : Fin p) := e.symm i - e.symm j
  have hn : ∏ j, ∏ i ∈ Iio j, f i j ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ prod_ne_zero_iff.mpr fun i hij ↦
      sub_ne_zero.mpr (e.symm.injective.ne (mem_Iio.mp hij).ne)
  have hs (i j : Fin p) : f (σ i) (σ j) = (u : ZMod p) * f i j := by
    simp only [σ, f, permCongr_apply, symm_apply_apply, mul_sub]
    rfl
  have h := σ.prod_Iio_comp_eq_sign_mul_prod (f := f) (fun i j ↦ (neg_sub _ _).symm)
  simp only [hs, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, pairs hp, pow_mul,
    ZMod.pow_card, σ, Perm.sign_permCongr] at h
  exact mul_right_cancel₀ hn h.symm

/-- Zolotarev's lemma at an odd prime, with no choice of generator. -/
theorem sign_mulLeft (hp : 2 < p) (u : (ZMod p)ˣ) :
    (Perm.sign (Units.mulLeft u) : ℤ) = quadraticChar (ZMod p) u := by
  have : Fact (2 < p) := ⟨hp⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [quadraticChar_eq_pow_of_char_ne_two hc u.ne_zero, ZMod.card, ← sign_cast hp]
  rcases Int.units_eq_one_or (Perm.sign (Units.mulLeft u)) with h | h <;>
    simp [h, ZMod.neg_one_ne_one]

/-- At odd prime order the complete measured table is the quadratic character. -/
theorem Single.quadratic (h : Single s) (hp : 2 < p) (n : ZMod p) :
    (table s n).det = quadraticChar (ZMod p) n := by
  by_cases hu : IsUnit n
  · obtain ⟨u, rfl⟩ := hu
    rw [h.unit, sign_mulLeft hp]
  rw [h.nonunit hu, MulChar.map_nonunit _ hu]

/-- The integer-indexed table includes zero at every multiple of the prime. -/
theorem Single.legendre (h : Single s) (hp : 2 < p) (n : ℤ) :
    (table s n).det = legendreSym p n := h.quadratic hp _

/-- Nontriviality at a prime forces the full conductor. -/
theorem Single.primitive (h : Single s) (hp : 2 < p) : h.character.IsPrimitive := by
  refine ((Nat.dvd_prime Fact.out).mp h.character.conductor_dvd_level).resolve_left ?_
  intro he
  have hone := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hc
  have ht := h.character_apply u
  rw [hone, MulChar.one_apply u.isUnit, h.quadratic hp, hu] at ht
  norm_num at ht

end TDCSG.Physics.Pulse

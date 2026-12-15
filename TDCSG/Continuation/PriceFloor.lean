/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PriceFloorBounds
public import TDCSG.Continuation.ResolutionBounds
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# The least level and degree of a principal tie below 0.758652

A tie this close to the unattained threshold forces divisibility by the odd prime
product through 47. The same product supplies the witness, paired with level two.
-/

@[expose] public section

namespace TDCSG.Continuation.PriceFloor

open Finset PrincipalFloor Resolution

private theorem divisibility_of_matches {B n m : ℕ} (hn : 0 < n) (h : Matches B n m) :
    oddLevel B ∣ n ∧ (oddLevel B).Coprime m := by
  let s := (range (B + 1)).filter fun p ↦ p.Prime ∧ p ≠ 2
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ∣ n ∧ ¬p ∣ m := by
    obtain ⟨hi, hp, htwo⟩ := mem_filter.mp hp
    exact ⟨hp, h.primes hp htwo (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  change (∏ p ∈ s, p) ∣ n ∧ (∏ p ∈ s, p).Coprime m
  refine ⟨?_, Nat.Coprime.prod_left fun p hp ↦
    (hs p hp).1.coprime_iff_not_dvd.mpr (hs p hp).2.2⟩
  refine (prod_dvd_prod_of_subset s n.primeFactors (fun p ↦ p) ?_).trans n.prod_primeFactors_dvd
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2.1, hn.ne'⟩

/-- Up to exchange, a near tie forces the odd prime product as a divisor of the
first level, and forces the second level to be even and coprime to the product. -/
theorem level_divisibility {n m : ℕ} {x : ℝ} (h : collision n m x)
    (hx : x ≤ 758652 / 1000000) :
    (oddLevel 47 ∣ n ∧ 2 ∣ m ∧ (oddLevel 47).Coprime m) ∨
      (oddLevel 47 ∣ m ∧ 2 ∣ n ∧ (oddLevel 47).Coprime n) := by
  have ht := threshold_lt_of_mem ⟨n, m, h⟩
  have hm := matches_of_collision h (hx.trans (by norm_num)) (gap_lt_pow ht hx)
  have aux {a b : ℕ} (ha : 0 < a) (hab : Matches 47 a b) :
      oddLevel 47 ∣ a ∧ 2 ∣ b ∧ (oddLevel 47).Coprime b := by
    obtain ⟨hd, hc⟩ := divisibility_of_matches ha hab
    exact ⟨hd, (hab.parity (by decide)).2, hc⟩
  exact hm.imp (aux h.1) (aux h.2.1)

/-- The least possible larger level for any genuine principal tie below the cutoff. -/
theorem least_max_level :
    IsLeast {k : ℕ | ∃ n m : ℕ, ∃ x ∈ Set.Ioo (0 : ℝ) (758652 / 1000000),
      collision n m x ∧ k = max n m} 307444891294245705 := by
  constructor
  · obtain ⟨x, hx, h⟩ := crossing
    refine ⟨oddLevel 47, 2, x, ⟨threshold_mem.1.trans hx.1, hx.2⟩, h, ?_⟩
    rw [oddLevel_47]
    decide
  · rintro k ⟨n, m, x, hx, h, rfl⟩
    rw [← oddLevel_47]
    rcases level_divisibility h hx.2.le with hn | hm
    · exact (Nat.le_of_dvd h.1 hn.1).trans (le_max_left n m)
    · exact (Nat.le_of_dvd h.2.1 hm.1).trans (le_max_right n m)

private theorem degree_eq_totient {n : ℕ} (hn : 0 < n) :
    Module.finrank ℚ (CyclotomicField n ℚ) = n.totient := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  let : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact IsCyclotomicExtension.Rat.finrank n (CyclotomicField n ℚ)

/-- The least possible larger cyclotomic degree for any genuine principal tie
below the cutoff. -/
theorem least_max_degree :
    IsLeast {k : ℕ | ∃ n m : ℕ, ∃ x ∈ Set.Ioo (0 : ℝ) (758652 / 1000000),
      collision n m x ∧ k = max (Module.finrank ℚ (CyclotomicField n ℚ))
        (Module.finrank ℚ (CyclotomicField m ℚ))} 85287729364992000 := by
  constructor
  · obtain ⟨x, hx, h⟩ := crossing
    refine ⟨oddLevel 47, 2, x, ⟨threshold_mem.1.trans hx.1, hx.2⟩, h, ?_⟩
    rw [degree_eq_totient h.1, degree_eq_totient h.2.1, totient_oddLevel_47, Nat.totient_two]
    decide
  · rintro k ⟨n, m, x, hx, h, rfl⟩
    rw [degree_eq_totient h.1, degree_eq_totient h.2.1, ← totient_oddLevel_47]
    rcases level_divisibility h hx.2.le with hn | hm
    · exact (Nat.le_of_dvd (Nat.totient_pos.mpr h.1) (Nat.totient_dvd_of_dvd hn.1)).trans
        (le_max_left n.totient m.totient)
    · exact (Nat.le_of_dvd (Nat.totient_pos.mpr h.2.1) (Nat.totient_dvd_of_dvd hm.1)).trans
        (le_max_right n.totient m.totient)

end TDCSG.Continuation.PriceFloor

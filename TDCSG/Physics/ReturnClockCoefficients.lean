/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ReturnResolventSeries
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Multiplicativity of return coefficients

The denominator reverses the sign on every other block. A single cut
supports only two reflected residues in a block, except at the midpoint.
-/

@[expose] public section

open Finset TDCSG.Continuation.ReturnResolvent

namespace TDCSG.Physics.ReturnClock

/-- Ordinary coefficients for a denominator of the form one plus a power. -/
def alternating (q : ℕ) (b : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k % (2 * q) < q then b (k % q) else -b (k % q)

/-- The normalized coefficients of the single cut at index one. -/
def singleCoefficient (q : ℕ) : ℕ → ℤ :=
  alternating q fun k ↦ if k = 1 ∨ k = q - 1 then 1 else 0

theorem alternating_periodic (q : ℕ) (b : ℕ → ℤ) :
    Function.Periodic (alternating q b) (2 * q) := by
  intro k
  have hd : q ∣ 2 * q := dvd_mul_left _ _
  simp [alternating, Nat.add_mod k (2 * q) q, Nat.mod_eq_zero_of_dvd hd]

theorem alternating_add {q : ℕ} (hq : 0 < q) (b : ℕ → ℤ) (k : ℕ) :
    alternating q b (k + q) = -alternating q b k := by
  have hs : (k + q) % (2 * q) < q ↔ ¬k % (2 * q) < q := by
    have hr := Nat.mod_lt k (show 0 < 2 * q by omega)
    rw [Nat.add_mod k q (2 * q), Nat.mod_eq_of_lt (show q < 2 * q by omega)]
    by_cases hk : k % (2 * q) < q
    · rw [Nat.mod_eq_of_lt (by omega : k % (2 * q) + q < 2 * q)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2 * q ≤ k % (2 * q) + q),
        Nat.mod_eq_of_lt (by omega : k % (2 * q) + q - 2 * q < 2 * q)]
      omega
  by_cases hk : k % (2 * q) < q <;> simp [alternating, hs, hk]

theorem alternating_of_lt {q k : ℕ} (hk : k < q) (b : ℕ → ℤ) :
    alternating q b k = b k := by
  simp [alternating, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k < 2 * q by omega), hk]

private theorem multiply_periodic {q : ℕ} (hq : 0 < q) (b : ℕ → ℤ)
    (h : ∀ i j : Fin (2 * q),
      alternating q b (i.val * j.val) = alternating q b i.val * alternating q b j.val) :
    ∀ i j : ℕ, alternating q b (i * j) = alternating q b i * alternating q b j := by
  intro i j
  have ht := h ⟨i % (2 * q), Nat.mod_lt _ (by omega)⟩ ⟨j % (2 * q), Nat.mod_lt _ (by omega)⟩
  have hm (k : ℕ) : k % (2 * q) % q = k % q := Nat.mod_mod_of_dvd k (dvd_mul_left _ _)
  have hmul : (i % (2 * q) * (j % (2 * q))) % q = (i * j) % q := by
    rw [Nat.mul_mod _ _ q, hm, hm, ← Nat.mul_mod]
  simpa only [alternating, hmul, ← Nat.mul_mod, Nat.mod_mod, hm] using ht

private theorem periodic_unit_nonzero {N : ℕ} [NeZero N] {c : ℕ → ℤ}
    (hper : Function.Periodic c N) (h₁ : c 1 = 1)
    (hmul : ∀ i j, c (i * j) = c i * c j) {r : ℕ} (hr : r.Coprime N) : c r ≠ 0 := by
  have he : r * ((r : ZMod N)⁻¹).val ≡ 1 [MOD N] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ZMod.mul_val_inv hr)
  have hv : c (r * ((r : ZMod N)⁻¹).val) = c 1 := by
    rw [← hper.map_mod_nat (r * ((r : ZMod N)⁻¹).val), ← hper.map_mod_nat 1, he]
  rw [hmul, h₁] at hv
  exact left_ne_zero_of_mul_eq_one hv

private theorem alternating_two_zero {q : ℕ} (hq : 2 ≤ q) {b : ℕ → ℤ} (h₁ : b 1 = 1)
    (hmul : ∀ i j, alternating q b (i * j) = alternating q b i * alternating q b j) :
    alternating q b 2 = 0 := by
  have he := hmul 2 (1 + q)
  rw [Nat.mul_add, Nat.mul_one, alternating_periodic, alternating_add (by omega),
    alternating_of_lt (show 1 < q by omega), h₁] at he
  linarith

private theorem alternating_even {q : ℕ} (hq : 2 ≤ q) {b : ℕ → ℤ} (h₁ : b 1 = 1)
    (hmul : ∀ i j, alternating q b (i * j) = alternating q b i * alternating q b j) :
    Even q := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  obtain ⟨k, hk⟩ : 2 ∣ 1 + q := by
    rw [← even_iff_two_dvd]
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  have hz := alternating_two_zero hq h₁ hmul
  have h := hmul 2 k
  rw [← hk, hz, zero_mul, alternating_add (by omega),
    alternating_of_lt (show 1 < q by omega), h₁] at h
  norm_num at h

private theorem exists_middle_unit {q : ℕ} (hq : 8 ≤ q) (he : Even q) :
    ∃ r : ℕ, 1 < r ∧ r < q - 1 ∧ r.Coprime (2 * q) := by
  have aux {r e : ℕ} (hr : Odd r) (he : r.Coprime e) (hqe : q = e + 2 * r) :
      r.Coprime (2 * q) := by
    have hq' : r.Coprime q := by rw [hqe, Nat.coprime_add_mul_right_right]; exact he
    exact hr.coprime_two_right.mul_right hq'
  by_cases hh : q % 4 = 0
  · refine ⟨q / 2 - 1, by omega, by omega, ?_⟩
    have ho : Odd (q / 2 - 1) := by rw [Nat.odd_iff]; omega
    exact aux ho ho.coprime_two_right (by omega)
  · have hqe : 2 ∣ q := even_iff_two_dvd.mp he
    refine ⟨q / 2 - 2, by omega, by omega, ?_⟩
    have ho : Odd (q / 2 - 2) := by rw [Nat.odd_iff]; omega
    have hc : (q / 2 - 2).Coprime 4 := (ho.coprime_two_right.pow_right 2)
    exact aux ho hc (by omega)

/-- The normalized single-cut coefficients are completely multiplicative
exactly at subdivisions of the half, quarter and sixth cuts. -/
theorem singleCoefficient_mul_iff {q : ℕ} (hq : 2 ≤ q) :
    (∀ i j, singleCoefficient q (i * j) = singleCoefficient q i * singleCoefficient q j) ↔
      q = 2 ∨ q = 4 ∨ q = 6 := by
  let b (k : ℕ) : ℤ := if k = 1 ∨ k = q - 1 then 1 else 0
  have h₁ : b 1 = 1 := by simp [b]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have he := alternating_even hq h₁ h
    have hq' : q < 8 := by
      by_contra! hq'
      obtain ⟨r, hr₁, hr₂, hr⟩ := exists_middle_unit hq' he
      have hN : NeZero (2 * q) := ⟨by omega⟩
      have hne := periodic_unit_nonzero (alternating_periodic q b)
        ((alternating_of_lt (show 1 < q by omega) b).trans h₁) h hr
      rw [alternating_of_lt (show r < q by omega)] at hne
      exact hne (by simp [b, show r ≠ 1 by omega, show r ≠ q - 1 by omega])
    have he' := even_iff_two_dvd.mp he
    omega
  · rintro (rfl | rfl | rfl) <;> apply multiply_periodic (by decide) <;> decide

private theorem hasSum_alternating {q : ℕ} (hq : 0 < q) (b : ℕ → ℤ) {v : ℂ}
    (hv : ‖v‖ < 1) :
    HasSum (fun k ↦ (alternating q b k : ℂ) * v ^ k)
      ((∑ k ∈ range q, (b k : ℂ) * v ^ k) / (1 + v ^ q)) := by
  have hp : Function.Periodic (fun k ↦ (alternating q b k : ℂ)) (2 * q) :=
    fun k ↦ congrArg (Int.cast (R := ℂ)) (alternating_periodic q b k)
  have hs := hasSum_table (show 0 < 2 * q by omega) hp hv
  have hnum :
      ∑ k ∈ range (2 * q), (alternating q b k : ℂ) * v ^ k =
        (∑ k ∈ range q, (b k : ℂ) * v ^ k) * (1 - v ^ q) := by
    rw [two_mul, sum_range_add, mul_sub, mul_one, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [add_comm q k, alternating_add hq, alternating_of_lt hk', Int.cast_neg, pow_add]
    ring
  rw [hnum] at hs
  have hden : 1 - v ^ (2 * q) = (1 - v ^ q) * (1 + v ^ q) := by
    rw [two_mul, pow_add]; ring
  rw [hden, mul_comm (1 - v ^ q), mul_div_mul_right _ _ (one_sub_pow_ne_zero hq.ne' hv)] at hs
  exact hs

/-- The normalized ordinary generating function, including the midpoint. -/
theorem hasSum_singleCoefficient {q : ℕ} (hq : 2 ≤ q) {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun k ↦ (singleCoefficient q k : ℂ) * v ^ k)
      ((if q = 2 then (2 : ℂ) else 1)⁻¹ * kernel q 1 v) := by
  rcases eq_or_lt_of_le hq with he | he
  · subst q
    have hs := hasSum_alternating (q := 2) (by decide)
      (fun k ↦ if k = 1 ∨ k = 2 - 1 then 1 else 0) hv
    have he' : (∑ k ∈ range 2, ((if k = 1 ∨ k = 2 - 1 then 1 else 0 : ℤ) : ℂ) * v ^ k) /
        (1 + v ^ 2) = (if (2 : ℕ) = 2 then (2 : ℂ) else 1)⁻¹ * kernel 2 1 v := by
      norm_num [sum_range_succ, kernel]
      ring
    rw [he'] at hs
    exact hs
  let b (k : ℕ) : ℤ := if k = 1 ∨ k = q - 1 then 1 else 0
  have hn : ∑ k ∈ range q, (b k : ℂ) * v ^ k = v + v ^ (q - 1) := by
    have hb (k : ℕ) : (b k : ℂ) * v ^ k =
        (if k = 1 then v ^ k else 0) + (if k = q - 1 then v ^ k else 0) := by
      unfold b
      split_ifs <;> simp_all
    simp_rw [hb, sum_add_distrib]
    rw [sum_ite_eq' _ _ (fun k : ℕ ↦ v ^ k), sum_ite_eq' _ _ (fun k : ℕ ↦ v ^ k)]
    simp [mem_range, show 1 < q by omega, show q - 1 < q by omega]
  have hs := hasSum_alternating (show 0 < q by omega) b hv
  rw [hn] at hs
  simpa [kernel, he.ne', singleCoefficient, b] using hs

/-- Integer subdivision preserves the explicit ordinary series after powering
the Cayley variable by the subdivision factor. -/
theorem hasSum_singleSubdivision {a q : ℕ} (hq : 2 ≤ q) {v : ℂ} (hv : ‖v ^ a‖ < 1) :
    HasSum (fun k ↦ (singleCoefficient q k : ℂ) * (v ^ a) ^ k)
      ((if q = 2 then (2 : ℂ) else 1)⁻¹ * kernel (a * q) a v) := by
  simpa only [kernel, pow_one, ← pow_mul, Nat.mul_sub_left_distrib, Nat.mul_one] using
    hasSum_singleCoefficient hq hv

/-- The positive mixture of the first and third cuts at ten bins. -/
def modTwenty : ℕ → ℤ :=
  alternating 10 fun k ↦ if k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9 then 1 else 0

/-- The positive mixture of the first and fifth cuts at twelve bins. -/
def modTwentyFour : ℕ → ℤ :=
  alternating 12 fun k ↦ if k = 1 ∨ k = 5 ∨ k = 7 ∨ k = 11 then 1 else 0

theorem modTwenty_mul (i j : ℕ) : modTwenty (i * j) = modTwenty i * modTwenty j :=
  multiply_periodic (by decide) _ (by decide) i j

theorem modTwentyFour_mul (i j : ℕ) : modTwentyFour (i * j) = modTwentyFour i * modTwentyFour j :=
  multiply_periodic (by decide) _ (by decide) i j

theorem hasSum_modTwenty {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun k ↦ (modTwenty k : ℂ) * v ^ k) (kernel 10 1 v + kernel 10 3 v) := by
  let b (k : ℕ) : ℤ := if k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9 then 1 else 0
  have hs := hasSum_alternating (q := 10) (by decide) b hv
  have he : (∑ k ∈ range 10, (b k : ℂ) * v ^ k) / (1 + v ^ 10) =
      kernel 10 1 v + kernel 10 3 v := by
    norm_num [sum_range_succ, kernel, b]
    ring
  rw [he] at hs
  exact hs

theorem hasSum_modTwentyFour {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun k ↦ (modTwentyFour k : ℂ) * v ^ k) (kernel 12 1 v + kernel 12 5 v) := by
  let b (k : ℕ) : ℤ := if k = 1 ∨ k = 5 ∨ k = 7 ∨ k = 11 then 1 else 0
  have hs := hasSum_alternating (q := 12) (by decide) b hv
  have he : (∑ k ∈ range 12, (b k : ℂ) * v ^ k) / (1 + v ^ 12) =
      kernel 12 1 v + kernel 12 5 v := by
    norm_num [sum_range_succ, kernel, b]
    ring
  rw [he] at hs
  exact hs

/-- At twenty, every proper divisor modulus identifies two units with
opposite coefficient values. -/
theorem modTwenty_primitive {d : ℕ} (hd : d ∣ 20) (hlt : d < 20) :
    ∃ k : ℕ, k.Coprime 20 ∧ k ≡ 1 [MOD d] ∧ modTwenty k = -1 := by
  have h : ∀ e : Fin 20, e.val ∣ 20 →
      ∃ k : Fin 20, k.val.Coprime 20 ∧ k.val ≡ 1 [MOD e.val] ∧
        modTwenty k.val = -1 := by decide
  obtain ⟨k, hk⟩ := h ⟨d, hlt⟩ hd
  exact ⟨k.val, hk⟩

/-- At twenty-four, every proper divisor modulus identifies two units with
opposite coefficient values. -/
theorem modTwentyFour_primitive {d : ℕ} (hd : d ∣ 24) (hlt : d < 24) :
    ∃ k : ℕ, k.Coprime 24 ∧ k ≡ 1 [MOD d] ∧ modTwentyFour k = -1 := by
  have h : ∀ e : Fin 24, e.val ∣ 24 →
      ∃ k : Fin 24, k.val.Coprime 24 ∧ k.val ≡ 1 [MOD e.val] ∧
        modTwentyFour k.val = -1 := by decide
  obtain ⟨k, hk⟩ := h ⟨d, hlt⟩ hd
  exact ⟨k.val, hk⟩

end TDCSG.Physics.ReturnClock

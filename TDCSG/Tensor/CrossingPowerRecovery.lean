/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.CrossingPowerRank

/-!
# Sharp simultaneous rank recovery for the crossing tensor powers
-/

@[expose] public section

open scoped BigOperators

namespace TDCSG.Tensor.CrossingPower

open Laminar (Recovery)
open Laminar.CrossingExample (reading)

noncomputable section

private theorem mismatches_total {n : ℕ} (w : Word n) :
    mismatches w (fun _ ↦ false) + mismatches w (fun _ ↦ true) = n := by
  have h (i : Fin n) : (¬ w i ≠ false) = (w i ≠ true) := by cases w i <;> simp
  simpa only [mismatches, h, Fintype.card_fin, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i ↦ w i ≠ false)

private def balanced (n : ℕ) : Word n := fun i ↦ decide (i.val < n / 2)

private theorem balanced_false (n : ℕ) : mismatches (balanced n) (fun _ ↦ false) = n / 2 := by
  have h (i : Fin n) : (balanced n i ≠ false) = (i.val < n / 2) := by
    simp [balanced]
  let e : {i : Fin n // i.val < n / 2} ≃ Fin (n / 2) :=
    { toFun i := ⟨i.1.val, i.2⟩
      invFun i := ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩, i.isLt⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  simpa only [mismatches, h, Fintype.card_subtype, Fintype.card_fin] using Fintype.card_congr e

private theorem exists_small_mismatches {n : ℕ} (w : Word n) :
    ∃ c, mismatches w (fun _ ↦ c) ≤ n / 2 := by
  have h := mismatches_total w
  by_cases hf : mismatches w (fun _ ↦ false) ≤ n / 2
  · exact ⟨false, hf⟩
  · exact ⟨true, by omega⟩

private theorem balanced_mismatches_le (n : ℕ) (c : Bool) :
    n / 2 ≤ mismatches (balanced n) (fun _ ↦ c) := by
  have h := mismatches_total (balanced n)
  have hf := balanced_false n
  cases c
  · exact hf.ge
  · omega

private theorem repeated_rank_iff (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (ρ : ℝ) :
    (∃ w : Word n, ∀ c, ρ * (4 : ℝ) ^ n ≤ m * reading (term w) (repeatedCut n c)) ↔
      ρ * (4 : ℝ) ^ n ≤ m * (4 : ℝ) ^ (n / 2) := by
  have h (w : Word n) (c : Bool) :
      (reading (term w) (repeatedCut n c) : ℝ) = (4 : ℝ) ^ mismatches w (fun _ ↦ c) := by
    simpa [repeatedCut] using congrArg (fun k : ℕ ↦ (k : ℝ)) (term_rank w (fun _ ↦ c))
  simp only [h]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨c, hc⟩ := exists_small_mismatches w
    exact (hw c).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc) hm)
  · intro hρ
    exact ⟨balanced n, fun c ↦ hρ.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (balanced_mismatches_le n c)) hm)⟩

/-- The sharp repeated-cut threshold with any nonnegative rank multiplier. -/
theorem repeated_weighted_iff (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (ρ : ℝ) :
    (∃ w : Word n, ∀ c, ρ * (4 : ℝ) ^ n ≤ m * reading (term w) (repeatedCut n c)) ↔
      ρ ≤ m / (4 : ℝ) ^ ((n + 1) / 2) := by
  rw [repeated_rank_iff n hm, le_div_iff₀ (by positivity)]
  have h : (4 : ℝ) ^ n = 4 ^ ((n + 1) / 2) * 4 ^ (n / 2) := by
    rw [← pow_add, show (n + 1) / 2 + n / 2 = n by omega]
  rw [h, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity)]

/-- Without a multiplier, the best shared-cut fraction is the inverse of four to the ceiling. -/
theorem repeated_raw_iff (n : ℕ) (ρ : ℝ) :
    (∃ w : Word n, ∀ c, ρ * (4 : ℝ) ^ n ≤ reading (term w) (repeatedCut n c)) ↔
      ρ ≤ ((4 : ℝ) ^ ((n + 1) / 2))⁻¹ := by
  simpa [one_div] using repeated_weighted_iff n (m := 1) zero_le_one ρ

/-- Independent cuts can match every letter of the summand word. -/
theorem independent_weighted_iff (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (ρ : ℝ) :
    (∃ w : Word n, ∀ v : Word n, ρ * (4 : ℝ) ^ n ≤ m * reading (term w) (mask v)) ↔
      ρ ≤ m / (4 : ℝ) ^ n := by
  rw [le_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨w, hw⟩
    simpa [term_rank, mismatches] using hw w
  · intro h
    refine ⟨fun _ ↦ false, fun v ↦ h.trans ?_⟩
    rw [term_rank]
    have hp : (1 : ℝ) ≤ (4 : ℝ) ^ mismatches (fun _ ↦ false) v :=
      one_le_pow₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hp hm

/-- Without a multiplier, the best fraction under independent masks is the inverse target rank. -/
theorem independent_raw_iff (n : ℕ) (ρ : ℝ) :
    (∃ w : Word n, ∀ v : Word n, ρ * (4 : ℝ) ^ n ≤ reading (term w) (mask v)) ↔
      ρ ≤ ((4 : ℝ) ^ n)⁻¹ := by
  simpa [one_div] using independent_weighted_iff n (m := 1) zero_le_one ρ

private theorem word_card (n : ℕ) : (Fintype.card (Word n) : ℝ) = (2 : ℝ) ^ n := by
  simp

/-- In the term-count convention the exact repeated-cut factor is one or one half by parity. -/
theorem repeated_recovery_iff (n : ℕ) (ρ : ℝ) :
    Recovery (target n) term (repeatedCut n) ρ ↔ ρ ≤ if n % 2 = 0 then 1 else 1 / 2 := by
  classical
  change (∃ w : Word n, ∀ c,
    ρ * reading (target n) (repeatedCut n c) ≤
      (Fintype.card (Word n) : ℝ) * reading (term w) (repeatedCut n c)) ↔ _
  have htarget (c : Bool) : reading (target n) (repeatedCut n c) = 4 ^ n :=
    target_rank (fun _ ↦ c)
  simp only [htarget, Nat.cast_pow, Nat.cast_ofNat, word_card]
  rw [repeated_weighted_iff n (by positivity)]
  have h : (4 : ℝ) ^ ((n + 1) / 2) = (2 : ℝ) ^ n * 2 ^ (n % 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h, div_mul_eq_div_div, div_self (by positivity)]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]

/-- The term-count factor for independently chosen cuts is the inverse number of words. -/
theorem independent_recovery_iff (n : ℕ) (ρ : ℝ) :
    Recovery (target n) term (@mask n) ρ ↔ ρ ≤ ((2 : ℝ) ^ n)⁻¹ := by
  classical
  change (∃ w : Word n, ∀ v,
    ρ * reading (target n) (mask v) ≤
      (Fintype.card (Word n) : ℝ) * reading (term w) (mask v)) ↔ _
  simp only [target_rank, word_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [independent_weighted_iff n (by positivity), show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by
    rw [← mul_pow]; norm_num, div_mul_eq_div_div, div_self (by positivity), one_div]

end

end TDCSG.Tensor.CrossingPower

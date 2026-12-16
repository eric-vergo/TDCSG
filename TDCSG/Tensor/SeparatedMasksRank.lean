/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.CrossingPowerRecovery

/-!
# Rank recovery over prefix cut words
-/

@[expose] public section

open scoped BigOperators

namespace TDCSG.Tensor.CrossingPower.SeparatedMasks

open Laminar (Recovery)
open Laminar.CrossingExample (reading)

/-- A word with ones in its first `k` places and zeros thereafter. -/
def prefixWord {n : ℕ} (k : Fin (n + 1)) : Word n := fun i ↦ decide (i.val < k.val)

/-- Different prefix lengths give different cut words. -/
theorem prefixWord_injective (n : ℕ) : Function.Injective (@prefixWord n) := by
  intro k l h
  by_contra hne
  have hdiff {a b : Fin (n + 1)} (hab : a < b) : prefixWord a ≠ prefixWord b := by
    let i : Fin n := ⟨a.val, by omega⟩
    have ha : ¬ i.val < a.val := Nat.lt_irrefl _
    have hb : i.val < b.val := hab
    intro he
    have hval := congrFun he i
    simp [prefixWord, ha, hb] at hval
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdiff hlt h
  · exact hdiff hgt h.symm

/-- An alternating term word starting with zero. -/
def alternating (n : ℕ) : Word n := fun i ↦ decide (i.val % 2 = 1)

private theorem mismatches_eq_sum {n : ℕ} (w v : Word n) :
    mismatches w v = ∑ i, if w i ≠ v i then 1 else 0 := by
  rw [mismatches, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Moving from prefix length `i` to `i + 1` changes just the mismatch at `i`. -/
theorem mismatches_prefix_step {n : ℕ} (w : Word n) (i : Fin n) :
    (mismatches w (prefixWord i.succ) : ℤ) =
      (mismatches w (prefixWord i.castSucc) : ℤ) + if w i then -1 else 1 := by
  classical
  let f (k : Fin (n + 1)) (j : Fin n) : ℕ := if w j ≠ prefixWord k j then 1 else 0
  have hf : ∑ j ∈ Finset.univ.erase i, f i.succ j =
      ∑ j ∈ Finset.univ.erase i, f i.castSucc j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j.val ≠ i.val :=
      fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [f, prefixWord, hlt]
  have hm (k : Fin (n + 1)) :
      mismatches w (prefixWord k) = (∑ j ∈ Finset.univ.erase i, f k j) + f k i := by
    rw [mismatches_eq_sum, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hlt : i.val < i.val + 1 := Nat.lt_succ_self _
  have hfc : f i.castSucc i = if w i then 1 else 0 := by
    cases hi : w i <;> simp [f, prefixWord, hi]
  have hfs : f i.succ i = if w i then 0 else 1 := by
    cases hi : w i <;> simp [f, prefixWord, hi, hlt]
  rw [hm, hm, hf, hfc, hfs, Nat.cast_add, Nat.cast_add]
  cases w i <;> simp [← sub_eq_add_neg]

/-- Comparing two successive realized prefix ranks reads the term's bit at that position. -/
theorem term_rank_prefix_lt_iff {n : ℕ} (w : Word n) (i : Fin n) :
    reading (term w) (mask (prefixWord i.castSucc)) <
      reading (term w) (mask (prefixWord i.succ)) ↔ w i = false := by
  simp only [term_rank, pow_lt_pow_iff_right₀ (show 1 < (4 : ℕ) by decide)]
  have h := mismatches_prefix_step w i
  cases hi : w i
  · simp only [hi, Bool.coe_false, ite_false] at h
    simp only [iff_true]
    omega
  · simp only [hi, ite_true] at h
    simp only [Bool.true_eq_false, iff_false]
    omega

/-- The labelled prefix rank profile identifies the word of summands. -/
theorem prefix_rank_profile_injective (n : ℕ) :
    Function.Injective
      (fun (w : Word n) (k : Fin (n + 1)) ↦ reading (term w) (mask (prefixWord k))) := by
  intro w u h
  funext i
  have hi : w i = false ↔ u i = false := by
    have he (k : Fin (n + 1)) : reading (term w) (mask (prefixWord k)) =
        reading (term u) (mask (prefixWord k)) := congrFun h k
    rw [← term_rank_prefix_lt_iff, ← term_rank_prefix_lt_iff, he, he]
  cases hw : w i <;> cases hu : u i <;> simp_all

/-- The entire mismatch walk of the alternating term across the prefix menu. -/
theorem alternating_mismatches (n : ℕ) (k : Fin (n + 1)) :
    mismatches (alternating n) (prefixWord k) = n / 2 + k.val % 2 := by
  rw [mismatches_eq_sum]
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    have hk : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk with hk | hk <;> simp [alternating, prefixWord, hk]
  | more n ih _ =>
    let l : Fin (n + 1) := ⟨k.val - 2, by omega⟩
    have htail :
        (∑ i : Fin n, if alternating (n + 2) i.succ.succ ≠
          prefixWord k i.succ.succ then 1 else 0) = n / 2 + l.val % 2 := by
      rw [← ih l]
      apply Finset.sum_congr rfl
      intro i _
      have ha : (i.val + 1 + 1) % 2 = i.val % 2 := by omega
      have hp : i.val + 1 + 1 < k.val ↔ i.val < l.val := by dsimp [l]; omega
      simp [alternating, prefixWord, ha, hp]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, htail]
    by_cases h₀ : k.val = 0
    · have hl : l.val = 0 := by dsimp [l]; omega
      simp [alternating, prefixWord, h₀, hl]
      omega
    by_cases h₁ : k.val = 1
    · have hl : l.val = 0 := by dsimp [l]; omega
      simp [alternating, prefixWord, h₁, hl]
      omega
    · have hk₀ : 0 < k.val := by omega
      have hk₁ : 1 < k.val := by omega
      have hl : l.val % 2 = k.val % 2 := by dsimp [l]; omega
      simp [alternating, prefixWord, hk₀, hk₁, hl]
      omega

private theorem prefix_zero (n : ℕ) : prefixWord (0 : Fin (n + 1)) = fun _ ↦ false := by
  funext i
  simp [prefixWord]

private theorem prefix_last (n : ℕ) :
    prefixWord (Fin.last n) = fun _ ↦ true := by
  funext i
  simp [prefixWord, i.isLt]

/-- The weighted recovery threshold over the whole prefix menu agrees with the threshold
for its two endpoints. -/
theorem prefix_weighted_iff (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (ρ : ℝ) :
    (∃ w : Word n, ∀ k : Fin (n + 1),
      ρ * (4 : ℝ) ^ n ≤ m * reading (term w) (mask (prefixWord k))) ↔
      ρ ≤ m / (4 : ℝ) ^ ((n + 1) / 2) := by
  constructor
  · rintro ⟨w, hw⟩
    apply (repeated_weighted_iff n hm ρ).mp
    refine ⟨w, fun c ↦ ?_⟩
    cases c
    · simpa only [prefix_zero, repeatedCut] using hw 0
    · simpa only [prefix_last, repeatedCut] using hw (Fin.last n)
  · intro hρ
    have he : ((n + 1) / 2) + n / 2 = n := by omega
    refine ⟨alternating n, fun k ↦ ?_⟩
    have hle : ρ * (4 : ℝ) ^ ((n + 1) / 2) ≤ m := (le_div_iff₀ (by positivity)).mp hρ
    rw [term_rank, alternating_mismatches, Nat.cast_pow, Nat.cast_ofNat]
    have hn : (4 : ℝ) ^ n = 4 ^ ((n + 1) / 2) * 4 ^ (n / 2) := by rw [← pow_add, he]
    rw [hn, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hm)

/-- The sharp raw retained fraction over all prefix masks. -/
theorem prefix_raw_iff (n : ℕ) (ρ : ℝ) :
    (∃ w : Word n, ∀ k : Fin (n + 1),
      ρ * reading (target n) (mask (prefixWord k)) ≤ reading (term w) (mask (prefixWord k))) ↔
      ρ ≤ ((4 : ℝ) ^ ((n + 1) / 2))⁻¹ := by
  simp only [target_rank, Nat.cast_pow, Nat.cast_ofNat]
  simpa only [one_mul, one_div] using prefix_weighted_iff n (m := 1) zero_le_one ρ

/-- The (2^n)-term normalized recovery threshold over all prefix masks. -/
theorem prefix_recovery_iff (n : ℕ) (ρ : ℝ) :
    Recovery (target n) term (fun k : Fin (n + 1) ↦ mask (prefixWord k)) ρ ↔
      ρ ≤ if n % 2 = 0 then 1 else 1 / 2 := by
  classical
  change (∃ w : Word n, ∀ k : Fin (n + 1),
    ρ * reading (target n) (mask (prefixWord k)) ≤
      (Fintype.card (Word n) : ℝ) * reading (term w) (mask (prefixWord k))) ↔ _
  have hc : (Fintype.card (Word n) : ℝ) = (2 : ℝ) ^ n := by simp
  simp only [target_rank, Nat.cast_pow, Nat.cast_ofNat, hc]
  rw [prefix_weighted_iff n (by positivity)]
  have h : (4 : ℝ) ^ ((n + 1) / 2) = (2 : ℝ) ^ n * 2 ^ (n % 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h, div_mul_eq_div_div, div_self (by positivity)]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]

end TDCSG.Tensor.CrossingPower.SeparatedMasks

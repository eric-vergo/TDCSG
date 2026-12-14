/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassificationTables

/-!
# From raw exit readings to the arithmetic table

A finite vector of recovered masses supplies the normalized coefficients.
The sine equation forces the first mass to be positive on every grid law.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

open Finset MeasureTheory

/-- Alternate the lower odd coefficients after division by the first entry. -/
def normalized (r : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Even n then 0 else (-1) ^ (n / (2 * r)) * (b (n % (2 * r) / 2) / b 0)

variable {r i : ℕ} {b : ℕ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {L h : ℝ}

theorem normalized_odd (hi : i < r) :
    normalized r b (2 * i + 1) = b i / b 0 := by
  have hb : 2 * i + 1 < 2 * r := by omega
  have ho : ¬Even (2 * i + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨i, rfl⟩
  rw [normalized, ite_eq_right ho, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb,
    show (2 * i + 1) / 2 = i by omega, pow_zero, one_mul]

theorem normalized_add (hr : 0 < r) (n : ℕ) :
    normalized r b (n + 2 * r) = -normalized r b n := by
  have he : Even (n + 2 * r) ↔ Even n := by simp only [even_iff_two_dvd]; omega
  simp only [normalized, he, Nat.add_mod_right, Nat.add_div_right _ (by omega : 0 < 2 * r),
    pow_succ]
  split <;> ring

private theorem normalized_fixed (h₀ : b 0 ≠ 0) :
    Fixed r (fun i ↦ normalized r b (2 * i + 1)) ↔ Fixed r b := by
  unfold Fixed
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have he : ∑ j ∈ range r, normalized r b (2 * j + 1) * wave r i j =
      (∑ j ∈ range r, b j * wave r i j) / b 0 := by
    rw [sum_div]
    exact sum_congr rfl fun j hj ↦ by rw [normalized_odd (mem_range.mp hj), div_mul_eq_mul_div]
  dsimp only
  rw [he, normalized_odd hi, ← mul_div_assoc, div_left_inj₀ h₀]

/-- Normalization preserves the sine test in both directions for every nonnegative,
nonzero finite mass vector. -/
theorem normalized_iff (hn : ∀ i < r, 0 ≤ b i) (hp : ∃ i < r, 0 < b i) :
    ReciprocalTable (2 * r) (normalized r b) ↔ Fixed r b := by
  have hr : 0 < r := by obtain ⟨i, hi, _⟩ := hp; omega
  have he : normalized r b 1 = b 0 / b 0 := normalized_odd hr
  constructor
  · intro ht
    have h₀ : b 0 ≠ 0 := by
      intro h
      have hx := ht.one
      rw [he, h, div_zero] at hx
      exact zero_ne_one hx
    exact (normalized_fixed h₀).mp (by simpa using ht.fixed)
  · intro h
    have h₀ := h.first_pos hn hp
    refine ⟨by omega, even_two_mul _, he.trans (div_self h₀.ne'), normalized_add hr,
      ?_, fun n ↦ ite_eq_left (even_two_mul n), ?_⟩
    · intro n hi
      rcases Nat.even_or_odd n with he' | ⟨j, rfl⟩
      · simp [normalized, he']
      · rw [normalized_odd (by omega : j < r)]
        exact div_nonneg (hn _ (by omega)) h₀.le
    · simpa using (normalized_fixed (r := r) h₀.ne').mpr h

theorem coeff_occupied (hg : ∀ᵐ t ∂μ, OnGrid r t) : ∃ i < r, 0 < coeff μ r i := by
  by_contra! h
  have ha : ∀ᵐ t ∂μ, ∀ i : Fin r, ¬(t = cut r i ∨ t = 1 - cut r i) := by
    apply ae_all_iff.mpr
    intro i
    have hc : 0 < copies r i := by unfold copies; split <;> norm_num
    have hz := h i i.isLt
    unfold coeff at hz
    have hm := (nonpos_of_mul_nonpos_right hz hc).antisymm measureReal_nonneg
    rw [ae_iff]
    simpa only [not_not] using ((measureReal_eq_zero_iff (by finiteness)).mp hm)
  obtain ⟨t, ⟨i, hi, he⟩, ht⟩ := (hg.and ha).exists
  exact ht ⟨i, hi⟩ (.inl he)

/-- The support test and a check against five explicit tables decide the finite
sine criterion with coprime multiplication from the recovered raw data. -/
theorem arithmetic_test (hL : 0 < L) (hh : 0 < h)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    decode (data μ L h) (nodes r L h) 0 = 0 ∧
        ArithmeticRow (2 * r) (normalized r (inferred (data μ L h) r L h)) ↔
      (∀ᵐ t ∂μ, OnGrid r t) ∧ Fixed r (coeff μ r) ∧ CoprimeMul (normalized r (coeff μ r)) := by
  rw [test_iff hL hh hμ]
  apply and_congr_right
  intro hg
  have he : inferred (data μ L h) r L h = coeff μ r := by
    funext i
    rw [inferred, recover_eq hL hh hg, coeff]
  have hn (i : ℕ) (_ : i < r) : 0 ≤ coeff μ r i := by
    unfold coeff copies
    split <;> positivity
  rw [he, ← reciprocal_coprime_iff, normalized_iff hn (coeff_occupied hg)]

/-- Finite comparisons, indexed only by odd entries of the lower half. -/
def Matches (r : ℕ) (b : ℕ → ℝ) : Prop :=
  (PrimitiveSize (2 * r) ∨ 2 * r = 6) ∧ ∀ i < r,
    b i / b 0 = if 2 * r = 6 then twelve (2 * i + 1) else row (2 * r) (2 * i + 1)

private theorem normalized_eq {c : ℕ → ℝ} (ht : ReciprocalTable (2 * r) c)
    (hm : ∀ i < r, b i / b 0 = c (2 * i + 1)) : normalized r b = c := by
  have hr : 0 < r := by have := ht.size; omega
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 2 * r
    · rcases Nat.even_or_odd n with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [← two_mul, ht.vanish, normalized, ite_eq_left (even_two_mul i)]
      · rw [normalized_odd (by omega : i < r), hm i (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 * r := ⟨n - 2 * r, by omega⟩
      rw [normalized_add hr, ht.add, ih k (by omega)]

theorem matches_iff : Matches r b ↔ ArithmeticRow (2 * r) (normalized r b) := by
  constructor
  · rintro ⟨hs, he⟩
    by_cases h : 2 * r = 6
    · simp only [ite_eq_left h] at he
      exact .inr ⟨h, normalized_eq (by rw [h]; exact twelve_table) he⟩
    · simp only [ite_eq_right h] at he
      exact .inl ⟨hs.resolve_right h, normalized_eq (hs.resolve_right h).table he⟩
  · rintro (⟨hs, he⟩ | ⟨h, he⟩)
    · have hn : 2 * r ≠ 6 := by unfold PrimitiveSize at hs; omega
      exact ⟨.inl hs, fun i hi ↦ by rw [ite_eq_right hn, ← normalized_odd hi, he]⟩
    · exact ⟨.inr h, fun i hi ↦ by rw [ite_eq_left h, ← normalized_odd hi, he]⟩

/-- A finite decision from `r` equally spaced positive frequencies and known mass one. -/
theorem finite_arithmetic_test (hL : 0 < L) (hh : 0 < h)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    decode (data μ L h) (nodes r L h) 0 = 0 ∧ Matches r (inferred (data μ L h) r L h) ↔
      (∀ᵐ t ∂μ, OnGrid r t) ∧ Fixed r (coeff μ r) ∧ CoprimeMul (normalized r (coeff μ r)) := by
  rw [matches_iff, arithmetic_test hL hh hμ]

end

end TDCSG.Continuation.ReciprocalGrid

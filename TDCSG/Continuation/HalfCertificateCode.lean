/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.HalfCertificateSound
public import TDCSG.Continuation.RealThermal

/-!
# Encoding completely multiplicative rows with integral traces
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half

noncomputable section

/-- Fourth or sixth roots throughout the row, allowing zero. -/
def Alphabet (u : Bool) (x : ℕ → ℂ) : Prop :=
  ∀ i, x i = 0 ∨ x i ^ (if u then 4 else 6 : ℕ) = 1

private def value (ζ : ℂ) (k : ℕ) := if k = 12 then 0 else ζ ^ k

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) {u : Bool} {x : ℕ → ℂ}

include hζ

private theorem value_mul {i j : ℕ} :
    value ζ (mul i j) = value ζ i * value ζ j := by
  by_cases hi : i = 12
  · simp [mul, value, hi]
  by_cases hj : j = 12
  · simp [mul, value, hj]
  have h : (i + j) % 12 ≠ 12 := by omega
  simp only [mul, beq_iff_eq, Bool.or_eq_true, hi, hj, or_self, ↓reduceIte, value, h]
  rw [← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (i + j) 12, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem value_inj {i j : ℕ} (hi : i ≤ 12) (hj : j ≤ 12)
    (he : value ζ i = value ζ j) : i = j := by
  have hz := hζ.ne_zero (by decide)
  unfold value at he
  split_ifs at he <;> first | omega | exact hζ.pow_inj (by omega) (by omega) he |
    exact absurd he (pow_ne_zero _ hz) | exact absurd he.symm (pow_ne_zero _ hz)

private theorem encodes (hx : Alphabet u x) (i : ℕ) :
    ∃ k ∈ options u 3, value ζ k = x i := by
  rcases hx i with he | he
  · exact ⟨12, by cases u <;> simp [options], by simp [value, he]⟩
  cases u
  · obtain ⟨a, ha, he⟩ :=
      (hζ.pow (by decide) (show 12 = 2 * 6 from rfl)).eq_pow_of_pow_eq_one he
    exact ⟨2 * a, by simp [options]; omega, by rw [value, ite_eq_right (by omega), pow_mul, he]⟩
  obtain ⟨a, ha, he⟩ :=
    (hζ.pow (by decide) (show 12 = 3 * 4 from rfl)).eq_pow_of_pow_eq_one he
  exact ⟨3 * a, by simp [options]; omega, by rw [value, ite_eq_right (by omega), pow_mul, he]⟩

private theorem conj_pow {i j : ℕ} (h : i + j = 12) : conj (ζ ^ i) = ζ ^ j := by
  have hd : DigitNorm.Digit ζ := .inr ⟨12, by decide, hζ.pow_eq_one⟩
  rw [map_pow, conj_inv hd, inv_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, h, hζ.pow_eq_one])

private theorem digit_eq {k : ℕ} (hk : k ∈ options u 3) :
    tr (value ζ k) = (digit k : ℂ) - 2 := by
  have h₆ : ζ ^ 6 = -1 := by
    have hs : (ζ ^ 6) ^ 2 = 1 := by rw [← pow_mul]; exact hζ.pow_eq_one
    exact (sq_eq_one_iff.mp hs).resolve_left (fun e ↦ absurd
      ((hζ.pow_eq_one_iff_dvd 6).mp e) (by decide))
  have h₂ : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
    have hn : ζ ^ 2 + 1 ≠ 0 := by
      intro h
      exact absurd (hζ.pow_inj (i := 2) (j := 6) (by decide) (by decide)
        ((eq_neg_of_add_eq_zero_left h).trans h₆.symm)) (by decide)
    apply (mul_eq_zero.mp (show (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 by
      linear_combination h₆)).resolve_left hn
  have h₈ : ζ ^ 8 = -ζ ^ 2 := by linear_combination ζ ^ 2 * h₆
  have h₉ : ζ ^ 9 = -ζ ^ 3 := by linear_combination ζ ^ 3 * h₆
  have h₁₀ : ζ ^ 10 = -ζ ^ 4 := by linear_combination ζ ^ 4 * h₆
  have hall : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 := by
    cases u <;> simp [options] at hk <;> omega
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [value, digit, tr, h₆, h₈, h₉, h₁₀, conj_pow hζ (show 2 + 10 = 12 by decide),
      conj_pow hζ (show 3 + 9 = 12 by decide), conj_pow hζ (show 4 + 8 = 12 by decide)]
  all_goals first | linear_combination h₂ | linear_combination -h₂

omit hζ in
private theorem bound {k : ℕ} (hk : k ∈ options u 3) : k ≤ 12 := by
  cases u <;> simp [options] at hk <;> omega

private theorem normalize (hx : Alphabet u x) :
    ∃ y : ℕ → ℂ, (y = x ∨ y = fun i ↦ conj (x i)) ∧
      ∃ k ∈ options u 2, value ζ k = y 2 := by
  obtain ⟨k, hk, he⟩ := encodes hζ hx 2
  by_cases ht : k ∈ options u 2
  · exact ⟨x, .inl rfl, k, ht, he⟩
  refine ⟨fun i ↦ conj (x i), .inr rfl, 12 - k, ?_, ?_⟩
  · cases u <;> simp [options] at * <;> omega
  have hl : 0 < k ∧ k < 12 := by cases u <;> simp [options] at * <;> omega
  dsimp only
  rw [← he, value, value, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact (conj_pow hζ (by omega : k + (12 - k) = 12)).symm

omit hζ in
/-- Encode either row independently. Conjugating the entire row leaves its traces
unchanged and lets us normalize the choice at two. -/
theorem encode (hx : Alphabet u x) (hm : ∀ i j, x (i * j) = x i * x j) :
    ∃ X, Codes u X ∧ (X 2 = 12 ↔ x 2 = 0) ∧ ∀ i, tr (x i) = (read X i : ℂ) := by
  have hz := Complex.isPrimitiveRoot_exp 12 (by decide)
  obtain ⟨y, hy, k, hk, he⟩ := normalize hz hx
  have hy' : Alphabet u y := by
    rcases hy with rfl | rfl
    · exact hx
    intro i
    rcases hx i with hi | hi
    · left; simp [hi]
    right; rw [← map_pow, hi, map_one]
  have hm' : ∀ i j, y (i * j) = y i * y j := by
    rcases hy with rfl | rfl <;> simp [hm]
  choose X hX hX' using encodes hz hy'
  have hfirst : X 2 = k :=
    value_inj hz (bound (hX _)) (by cases u <;> simp [options] at hk <;> omega)
      ((hX' _).trans he.symm)
  refine ⟨X, ⟨hfirst.symm ▸ hk, hX, ?_⟩, ?_, ?_⟩
  · intro i j
    refine value_inj hz (bound (hX _)) (by unfold mul; split <;> omega) ?_
    rw [value_mul hz, hX', hX', hX', hm']
  · have h : X 2 = 12 ↔ y 2 = 0 := by
      rw [← hX']
      exact ⟨fun he ↦ by simp [value, he], fun he ↦ value_inj hz (bound (hX _))
        le_rfl (by simpa [value] using he)⟩
    rw [h]
    rcases hy with rfl | rfl <;> simp
  intro i
  have ht : tr (x i) = tr (y i) := by
    rcases hy with rfl | rfl <;> simp [tr, add_comm]
  rw [ht, ← hX', digit_eq hz (hX i), read]
  push_cast
  rfl

end

end TDCSG.Continuation.RealThermal.Half

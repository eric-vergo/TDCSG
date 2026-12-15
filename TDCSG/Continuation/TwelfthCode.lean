/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TwelfthSound

/-!
# The two trace coordinates of twelfth roots
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.Twelfth

noncomputable section

/-- Zero off support, and any twelfth root on support. -/
def Allowed (x : ℕ → ℂ) : Prop := ∀ i, x i = 0 ∨ x i ^ 12 = 1

def value (ζ : ℂ) (k : ℕ) := if k = 12 then 0 else ζ ^ k

variable {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) {x : ℕ → ℂ}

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

private theorem value_inj {i j : ℕ} (hi : i < 13) (hj : j < 13)
    (he : value ζ i = value ζ j) : i = j := by
  have hz := hζ.ne_zero (by decide)
  unfold value at he
  split_ifs at he <;> first | omega | exact hζ.pow_inj (by omega) (by omega) he |
    exact absurd he (pow_ne_zero _ hz) | exact absurd he.symm (pow_ne_zero _ hz)

private theorem encodes (hx : Allowed x) (i : ℕ) :
    ∃ k < 13, value ζ k = x i := by
  rcases hx i with he | he
  · exact ⟨12, by decide, by simp [value, he]⟩
  obtain ⟨a, ha, he⟩ := hζ.eq_pow_of_pow_eq_one he
  exact ⟨a, by omega, by rw [value, ite_eq_right (by omega), he]⟩

private theorem conj_pow {i j : ℕ} (h : i + j = 12) : conj (ζ ^ i) = ζ ^ j := by
  have hd : DigitNorm.Digit ζ := .inr ⟨12, by decide, hζ.pow_eq_one⟩
  rw [map_pow, conj_inv hd, inv_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, h, hζ.pow_eq_one])

private theorem digit_eq {k : ℕ} (hk : k < 13) :
    tr (value ζ k) = (digit k : ℂ) - 2 + (radical k - 2 : ℂ) * tr ζ := by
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
  have h₇ : ζ ^ 7 = -ζ := by linear_combination ζ * h₆
  have h₁₁ : ζ ^ 11 = -ζ ^ 5 := by linear_combination ζ ^ 5 * h₆
  have hz : conj ζ = ζ ^ 11 := by simpa using conj_pow hζ (show 1 + 11 = 12 by decide)
  interval_cases k <;>
    norm_num [value, digit, radical, tr, hz, h₆, h₇, h₈, h₉, h₁₀, h₁₁,
      conj_pow hζ (show 2 + 10 = 12 by decide), conj_pow hζ (show 3 + 9 = 12 by decide),
      conj_pow hζ (show 4 + 8 = 12 by decide), conj_pow hζ (show 5 + 7 = 12 by decide)]
  all_goals first | ring1 | linear_combination h₂ | linear_combination -h₂

theorem square : tr ζ ^ 2 = 3 := by
  have h := tr_sq (x := ζ) (.inr ⟨12, by decide, hζ.pow_eq_one⟩) (hζ.ne_zero (by decide))
  have h' := digit_eq hζ (k := 2) (by decide)
  norm_num [digit, radical, value] at h'
  linear_combination h' - h

private theorem normalize (hx : Allowed x) :
    ∃ y : ℕ → ℂ, (y = x ∨ y = fun i ↦ conj (x i)) ∧
      ∃ k ∈ initial, value ζ k = y 2 := by
  obtain ⟨k, hk, he⟩ := encodes hζ hx 2
  by_cases ht : k ∈ initial
  · exact ⟨x, .inl rfl, k, ht, he⟩
  refine ⟨fun i ↦ conj (x i), .inr rfl, 12 - k, ?_, ?_⟩
  · simp [initial] at *; omega
  have hl : 0 < k ∧ k < 12 := by simp [initial] at ht; omega
  dsimp only
  rw [← he, value, value, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact (conj_pow hζ (by omega : k + (12 - k) = 12)).symm

/-- Either orientation of the row gives the same two trace coordinates. -/
theorem encode (hx : Allowed x) (ho : x 1 = 1) (hm : ∀ i j, x (i * j) = x i * x j) :
    ∃ X, Row X ∧ X 1 = 0 ∧ (X 2 = 12 ↔ x 2 = 0) ∧
      (∀ i, tr (x i) = (read X i : ℂ) + (root X i : ℂ) * tr ζ) ∧
      (∀ i, value ζ (X i) = x i ∨ value ζ (X i) = conj (x i)) := by
  obtain ⟨y, hy, k, hk, he⟩ := normalize hζ hx
  have hy' : Allowed y := by
    rcases hy with rfl | rfl
    · exact hx
    intro i
    rcases hx i with hi | hi
    · left; simp [hi]
    right; rw [← map_pow, hi, map_one]
  have hm' : ∀ i j, y (i * j) = y i * y j := by
    rcases hy with rfl | rfl <;> simp [hm]
  choose X hX hX' using encodes hζ hy'
  have hfirst : X 2 = k :=
    value_inj hζ (hX _) (by simp [initial] at hk; omega)
      ((hX' _).trans he.symm)
  refine ⟨X, ⟨hfirst.symm ▸ hk, hX, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine value_inj hζ (hX _) (by unfold mul; split <;> omega) ?_
    rw [value_mul hζ, hX', hX', hX', hm']
  · have hone : y 1 = 1 := by rcases hy with rfl | rfl <;> simp [ho]
    exact value_inj hζ (hX _) (by decide) (by rw [hX', hone]; simp [value])
  · have h : X 2 = 12 ↔ y 2 = 0 := by
      rw [← hX']
      exact ⟨fun he ↦ by simp [value, he], fun he ↦ value_inj hζ (hX _)
        (by decide) (by simpa [value] using he)⟩
    rw [h]
    rcases hy with rfl | rfl <;> simp
  · intro i
    have ht : tr (x i) = tr (y i) := by
      rcases hy with rfl | rfl <;> simp [tr, add_comm]
    rw [ht, ← hX', digit_eq hζ (hX i), read, root]
    push_cast
    rfl
  intro i
  rw [hX']
  rcases hy with rfl | rfl <;> simp

end

end TDCSG.Continuation.RealThermal.Half.Twelfth

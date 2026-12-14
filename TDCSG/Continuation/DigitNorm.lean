/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.NumberTheory.NumberField.House

/-!
# Congruences between roots of unity and zero

A digit is zero or a complex root of unity. Its value modulo any integer at least three
determines it exactly. Modulo two the only ambiguity is sign. The four-sign theorem
also detects when the sum of two digits is congruent to one.

All congruences mean integrality of the indicated quotient over the integers.
-/

@[expose] public section

namespace TDCSG.Continuation.DigitNorm

/-- Zero or a complex root of unity, with no prescribed common order. -/
def Digit (a : ℂ) : Prop :=
  a = 0 ∨ ∃ n : ℕ, 0 < n ∧ a ^ n = 1

variable {a b : ℂ}

namespace Digit

/-- Zero is an allowed digit. -/
theorem zero : Digit 0 := Or.inl rfl

/-- One is an allowed digit. -/
theorem one : Digit 1 := Or.inr ⟨1, by decide, pow_one _⟩

/-- Multiplicative characters with finite unit group take digit values, including at nonunits. -/
theorem mulChar {R : Type*} [CommRing R] [Finite Rˣ] (χ : MulChar R ℂ) (x : R) :
    Digit (χ x) := by
  by_cases h : IsUnit x
  · let := Fintype.ofFinite Rˣ
    exact Or.inr ⟨Fintype.card Rˣ, Fintype.card_pos,
      (mem_rootsOfUnity' _ _).mp (χ.apply_mem_rootsOfUnity h.unit)⟩
  · exact Or.inl (χ.map_nonunit h)

/-- A product of digits is a digit. -/
theorem mul (ha : Digit a) (hb : Digit b) : Digit (a * b) := by
  rcases ha with rfl | ⟨m, hm, ha⟩
  · simpa using zero
  rcases hb with rfl | ⟨n, hn, hb⟩
  · simpa using zero
  refine Or.inr ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, ha, Nat.mul_comm, pow_mul, hb, one_pow, one_pow, one_mul]

/-- Signs can be absorbed into digits. -/
theorem neg (ha : Digit a) : Digit (-a) := by
  have h : Digit (-1) := Or.inr ⟨2, by decide, by norm_num⟩
  simpa using h.mul ha

/-- Inversion preserves digits, with zero sent to zero. -/
theorem inv (ha : Digit a) : Digit a⁻¹ := by
  rcases ha with rfl | ⟨n, hn, h⟩
  · simpa using zero
  exact Or.inr ⟨n, hn, by rw [inv_pow, h, inv_one]⟩

/-- A quotient of digits is a digit, even with the totalized division by zero. -/
theorem div (ha : Digit a) (hb : Digit b) : Digit (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

/-- Every natural power of a digit is a digit. -/
theorem pow (ha : Digit a) (n : ℕ) : Digit (a ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

/-- Digits are algebraic integers. -/
theorem isIntegral (ha : Digit a) : IsIntegral ℤ a := by
  rcases ha with rfl | ⟨n, hn, h⟩
  · exact isIntegral_zero
  exact .of_pow hn (by rw [h]; exact isIntegral_one)

/-- A nonzero digit lies on the unit circle. -/
theorem norm_eq_one (ha : Digit a) (ha₀ : a ≠ 0) : ‖a‖ = 1 := by
  obtain ⟨_, hn, h⟩ := ha.resolve_left ha₀
  exact Complex.norm_eq_one_of_pow_eq_one h hn.ne'

/-- The modulus distinguishes zero from the roots of unity. -/
theorem norm_eq_zero_or_one (ha : Digit a) : ‖a‖ = 0 ∨ ‖a‖ = 1 := by
  by_cases h : a = 0
  · exact Or.inl (norm_eq_zero.mpr h)
  exact Or.inr (ha.norm_eq_one h)

/-- Every digit lies in the closed unit disk. -/
theorem norm_le_one (ha : Digit a) : ‖a‖ ≤ 1 := by
  rcases ha.norm_eq_zero_or_one with h | h <;> simp [h]

end Digit

open IntermediateField NumberField

private theorem map_digit {K : IntermediateField ℚ ℂ} {x : K}
    (h : Digit (x : ℂ)) (φ : K →+* ℂ) : Digit (φ x) := by
  rcases h with h | ⟨n, hn, h⟩
  · have hx : x = 0 := Subtype.ext h
    exact Or.inl (by rw [hx, map_zero])
  have hx : x ^ n = 1 := K.val.injective (by rw [map_pow, map_one]; exact h)
  exact Or.inr ⟨n, hn, by rw [← map_pow, hx, map_one]⟩

private theorem lift_pair (ha : Digit a) (hb : Digit b) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∃ x y : K,
      (x : ℂ) = a ∧ (y : ℂ) = b ∧ ∀ φ : K →+* ℂ, Digit (φ x) ∧ Digit (φ y) := by
  have hK : NumberField ℚ⟮a, b⟯ :=
    { to_finiteDimensional := finiteDimensional_adjoin_pair
        ha.isIntegral.tower_top hb.isIntegral.tower_top }
  exact ⟨_, hK, AdjoinPair.gen₁ ℚ a b, AdjoinPair.gen₂ ℚ a b, rfl, rfl,
    fun φ ↦ ⟨map_digit ha φ, map_digit hb φ⟩⟩

private theorem zero_of_small {K : IntermediateField ℚ ℂ} [NumberField K] (z : K)
    (hi : IsIntegral ℤ (K.val z)) (h : ∀ φ : K →+* ℂ, ‖φ z‖ < 1) :
    K.val z = 0 := by
  have hz : IsIntegral ℤ z :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp hi
  by_contra hne
  have hn : (⟨z, hz⟩ : 𝓞 K) ≠ 0 := by
    intro he
    have he' : z = 0 := RingOfIntegers.ext_iff.mp he
    exact hne (by rw [he', map_zero])
  obtain ⟨φ, hφ⟩ := exists_conjugate_one_le_norm hn
  exact (h φ).not_ge hφ

/-- Reduction modulo any natural number at least three separates all digits. -/
theorem eq_of_integral_div {k : ℕ} (ha : Digit a) (hb : Digit b) (hk : 3 ≤ k)
    (h : IsIntegral ℤ ((a - b) / k)) : a = b := by
  obtain ⟨K, hK, x, y, rfl, rfl, hd⟩ := lift_pair ha hb
  have he : K.val ((x - y) / k) = ((x : ℂ) - y) / k := by
    rw [map_div₀, map_sub, map_natCast]; rfl
  rw [← he] at h
  have h₀ := zero_of_small _ h fun φ ↦ by
    rw [map_div₀, map_sub, map_natCast, norm_div, Complex.norm_natCast]
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    apply (div_lt_one (by linarith : (0 : ℝ) < k)).mpr
    linarith [norm_sub_le (φ x) (φ y), (hd φ).1.norm_le_one, (hd φ).2.norm_le_one]
  rw [he, div_eq_zero_iff] at h₀
  exact sub_eq_zero.mp (h₀.resolve_right (Nat.cast_ne_zero.mpr (by omega)))

/-- Equal residues modulo two allow only equality or a pair of antipodes on the unit circle. -/
theorem eq_or_neg_of_integral_half (ha : Digit a) (hb : Digit b)
    (h : IsIntegral ℤ ((a - b) / 2)) : a = b ∨ (a = -b ∧ ‖a‖ = 1) := by
  have hi : IsIntegral ℤ ((a ^ 2 - b ^ 2) / (↑(4 : ℕ) : ℂ)) := by
    rw [show (a ^ 2 - b ^ 2) / (↑(4 : ℕ) : ℂ) = (a - b) / 2 * ((a - b) / 2 + b) by
      push_cast; ring]
    exact h.mul (h.add hb.isIntegral)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (eq_of_integral_div (ha.pow 2) (hb.pow 2) (by decide) hi) with he | he
  · exact Or.inl he
  by_cases h₀ : a = 0
  · exact Or.inl (by symm; simpa [h₀] using he)
  exact Or.inr ⟨he, ha.norm_eq_one h₀⟩

private def signProduct {R : Type} [CommRing R] (u v : R) : R :=
  (1 + u + v) * (1 + u - v) * (1 - u + v) * (1 - u - v)

private theorem norm_signProduct_le (ha : Digit a) (hb : Digit b) :
    ‖signProduct a b‖ ≤ 9 := by
  have ha' := (ha.pow 2).norm_le_one
  have hb' := (hb.pow 2).norm_le_one
  have hp : ‖a ^ 2 + b ^ 2‖ ≤ 2 := by linarith [norm_add_le (a ^ 2) (b ^ 2)]
  have hm : ‖a ^ 2 - b ^ 2‖ ≤ 2 := by linarith [norm_sub_le (a ^ 2) (b ^ 2)]
  rw [show signProduct a b = 1 - 2 * (a ^ 2 + b ^ 2) + (a ^ 2 - b ^ 2) ^ 2 by
    unfold signProduct; ring]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_one, norm_mul, norm_pow, Complex.norm_ofNat]
  nlinarith [norm_nonneg (a ^ 2 - b ^ 2)]

private theorem integral_signProduct (ha : Digit a) (hb : Digit b)
    (h : IsIntegral ℤ ((1 + a + b) / 2)) : IsIntegral ℤ (signProduct a b / 16) := by
  let t := (1 + a + b) / 2
  rw [show signProduct a b / 16 = t * (t - b) * (t - a) * (t - a - b) by
    unfold signProduct t; ring]
  exact ((h.mul (h.sub hb.isIntegral)).mul (h.sub ha.isIntegral)).mul
    ((h.sub ha.isIntegral).sub hb.isIntegral)

/-- A sum of three digits starting with one is even only if some signing vanishes. -/
theorem four_signs (ha : Digit a) (hb : Digit b) (h : IsIntegral ℤ ((1 + a + b) / 2)) :
    1 + a + b = 0 ∨ 1 + a - b = 0 ∨ 1 - a + b = 0 ∨ 1 - a - b = 0 := by
  obtain ⟨K, hK, x, y, rfl, rfl, hd⟩ := lift_pair ha hb
  have hi := integral_signProduct ha hb h
  have he : K.val (signProduct x y / 16) = signProduct (x : ℂ) y / 16 := by
    simp only [signProduct, map_mul, map_add, map_sub, map_one, map_div₀, map_ofNat]
    rfl
  rw [← he] at hi
  have h₀ := zero_of_small _ hi fun φ ↦ by
    have hm : φ (signProduct x y / 16) = signProduct (φ x) (φ y) / 16 := by
      simp only [signProduct, map_mul, map_add, map_sub, map_one, map_div₀, map_ofNat]
    rw [hm, norm_div, Complex.norm_ofNat]
    linarith [norm_signProduct_le (hd φ).1 (hd φ).2]
  rw [he] at h₀
  simpa [signProduct, div_eq_zero_iff, mul_eq_zero, or_assoc] using h₀

private theorem digit_of_signed_zero {c : ℂ} (hc : Digit c) (ha : Digit a) (hb : Digit b)
    (h : c + a + b = 0 ∨ c + a - b = 0 ∨ c - a + b = 0 ∨ c - a - b = 0) :
    Digit ((c + a + b) / 2) := by
  rcases h with h | h | h | h
  · rw [h, zero_div]
    exact Digit.zero
  · rw [show (c + a + b) / 2 = b by linear_combination h / 2]
    exact hb
  · rw [show (c + a + b) / 2 = a by linear_combination h / 2]
    exact ha
  · rw [show (c + a + b) / 2 = c by linear_combination -h / 2]
    exact hc

/-- Three digits sum to an even algebraic integer exactly when a signed sum vanishes.
There is no need for a nonzero reference digit. -/
theorem three_digits_iff {c : ℂ} (hc : Digit c) (ha : Digit a) (hb : Digit b) :
    IsIntegral ℤ ((c + a + b) / 2) ↔
      c + a + b = 0 ∨ c + a - b = 0 ∨ c - a + b = 0 ∨ c - a - b = 0 := by
  constructor
  · intro h
    by_cases hc₀ : c = 0
    · subst c
      simp only [zero_add] at h ⊢
      have ht := eq_or_neg_of_integral_half ha hb.neg (by simpa using h)
      rcases ht with he | ⟨he, _⟩
      · exact Or.inl (by rw [he, neg_add_cancel])
      · exact Or.inr (Or.inl (sub_eq_zero.mpr (by simpa using he)))
    have hi : IsIntegral ℤ ((1 + a / c + b / c) / 2) := by
      rw [← div_self hc₀, ← add_div, ← add_div, div_right_comm]
      rw [div_eq_mul_inv _ c]
      exact h.mul hc.inv.isIntegral
    have hs := four_signs (ha.div hc) (hb.div hc) hi
    rw [← div_self hc₀, ← add_div, ← add_div, ← sub_div, ← sub_div, ← add_div, ← sub_div] at hs
    simpa [div_eq_zero_iff, hc₀] using hs
  · exact fun h ↦ (digit_of_signed_zero hc ha hb h).isIntegral

/-- Half an even sum of three digits is again a digit. -/
theorem digit_of_integral_half {c : ℂ} (hc : Digit c) (ha : Digit a) (hb : Digit b)
    (hi : IsIntegral ℤ ((c + a + b) / 2)) : Digit ((c + a + b) / 2) :=
  digit_of_signed_zero hc ha hb ((three_digits_iff hc ha hb).mp hi)

end TDCSG.Continuation.DigitNorm

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStride

/-!
# Keeping the sixth coefficient

For a first disagreement at two, use the relation between coefficients three and six.
Both rows must take either zero or the same phase at three. This yields a lower bound
of one sixteenth after removing the leading power, including at the dyadic endpoint.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.EntryCollision

open StableStride

variable {q : ℝ}

private theorem powers (hq : 0 ≤ q) (h : q ≤ 1 / 2) :
    q ^ 2 ≤ 1 / 4 ∧ q ^ 3 ≤ 1 / 8 ∧ q ^ 4 ≤ 1 / 16 ∧ q ^ 5 ≤ 1 / 32 := by
  have hp (k : ℕ) := pow_le_pow_left₀ hq h k
  exact ⟨by simpa using (show q ^ 2 ≤ 1 / 4 from (hp 2).trans (by norm_num)),
    (hp 3).trans (by norm_num), (hp 4).trans (by norm_num), (hp 5).trans (by norm_num)⟩

/-- A translation of the reverse triangle inequality. -/
theorem norm_difference (x y : ℂ) : ‖x‖ - ‖y‖ ≤ ‖x + y‖ := by
  simpa using norm_sub_norm_le x (-y)

/-- Terms three and six cannot both cancel the contribution from two and four. -/
private theorem core_bound (hq : 0 ≤ q) (h : q ≤ 1 / 2) {z a b : ℂ} (hz : ‖z‖ = 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : a = 0 ∨ b = 0 ∨ a = b) :
    1 / 4 ≤ ‖z * (1 + (q : ℂ) ^ 2 * z) +
      ((q : ℂ) * (a - b) + (q : ℂ) ^ 4 * z * a)‖ := by
  obtain ⟨h₂, _, h₄, _⟩ := powers hq h
  have hlow := norm_difference 1 ((q : ℂ) ^ 2 * z)
  rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq, hz,
    mul_one] at hlow
  apply le_trans _ (norm_difference _ _)
  rw [norm_mul, hz, one_mul]
  rcases hab with rfl | rfl | rfl
  · simp only [zero_sub, mul_zero, add_zero, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hq]
    nlinarith
  · have he : (q : ℂ) * (a - 0) + (q : ℂ) ^ 4 * z * a =
        (q : ℂ) * a * ((↑(1 - q) : ℂ) + q * (1 + (q : ℂ) ^ 2 * z)) := by
      push_cast
      ring
    rw [he]
    have ht := norm_add_le (↑(1 - q) : ℂ) ((q : ℂ) * (1 + (q : ℂ) ^ 2 * z))
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hq] at ht
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
    have ht' := mul_le_mul (show q * ‖a‖ ≤ q by nlinarith) ht (norm_nonneg _) hq
    nlinarith [mul_nonneg (show 0 ≤ 1 - q ^ 2 by linarith)
      (sub_nonneg.mpr hlow), pow_nonneg hq 4]
  · simp only [sub_self, mul_zero, zero_add, norm_mul, norm_pow, hz, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hq]
    nlinarith [pow_nonneg hq 4]

/-- The first five terms of the difference after dividing by the leading power. -/
theorem two_prefix (hq : 0 ≤ q) (h : q ≤ 1 / 2) {z a b c : ℂ} (hz : ‖z‖ = 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : a = 0 ∨ b = 0 ∨ a = b) (hc : ‖c‖ ≤ 1) :
    1 / 8 ≤ ‖z + (a - b) * q + z ^ 2 * (q : ℂ) ^ 2 + c * (q : ℂ) ^ 3 +
      z * a * (q : ℂ) ^ 4‖ := by
  have h₃ := (powers hq h).2.1
  have he : z + (a - b) * q + z ^ 2 * (q : ℂ) ^ 2 + c * (q : ℂ) ^ 3 +
      z * a * (q : ℂ) ^ 4 = z * (1 + (q : ℂ) ^ 2 * z) +
      ((q : ℂ) * (a - b) + (q : ℂ) ^ 4 * z * a) + c * (q : ℂ) ^ 3 := by ring
  rw [he]
  apply le_trans _ (norm_difference _ _)
  rw [norm_mul c, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq]
  linarith [core_bound hq h hz ha hb hab, mul_le_mul_of_nonneg_right hc (pow_nonneg hq 3)]

end TDCSG.Continuation.EntryCollision

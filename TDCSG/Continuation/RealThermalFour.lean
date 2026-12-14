/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalThree

/-!
# The forbidden pair of base-four carries

Two nonzero carries at distance two would require both a large sum and a large
difference of the same two traces. Squaring at index two supplies such a pair
for the full row.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

variable {n : ℕ} {x y c e : ℕ → ℂ}

private theorem tri_digit {z : ℂ} (h : z = 0 ∨ z = 1 ∨ z = -1) : Digit z := by
  rcases h with rfl | rfl | rfl
  · exact Digit.zero
  · exact Digit.one
  · exact Digit.one.neg

namespace Mixed

variable (h : Mixed x y c e 1 4 n)
include h

/-- Each reversed carry is also zero or a sign. -/
theorem reverse_trit (i : ℕ) (hi : i ≤ n) : e i = 0 ∨ e i = 1 ∨ e i = -1 := by
  have ht := h.forward.trit h.bounds (n - i) (by omega)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.reflected i hi) with he | he
  · rwa [he]
  rcases ht with ht | ht | ht <;> simp [he, ht]

/-- The base-four forward equation reads a difference. -/
theorem fwd (i : ℕ) (hi : i < n) : diff x y i = 4 * c i - c (i + 1) := by
  simpa using h.forward.step i hi

/-- The reverse equation reads a sum. -/
theorem rev (i : ℕ) (hi : i < n) : total x y i = 4 * e (i + 1) - e i := by
  simpa using h.backward i hi

/-- Matching the two carries modulo two is enough to match their supports. -/
theorem bits (i : ℕ) (hi : i < n) : c (i + 1) = 0 ↔ e i = 0 := by
  have h₁ := h.fwd i hi
  have h₂ := h.rev i hi
  rw [diff] at h₁
  rw [total] at h₂
  have hi' : IsIntegral ℤ ((c (i + 1) - e i) / 2) := by
    rw [show (c (i + 1) - e i) / 2 = tr (y i) + 2 * (c i - e (i + 1)) by
      linear_combination h₁ / 2 - h₂ / 2, two_mul]
    have hz := (h.forward.integral h.bounds (by decide) i hi.le).sub (h.integral _ hi)
    exact (tr_integral (h.right i)).add (hz.add hz)
  rcases eq_or_neg_of_integral_half (tri_digit (h.forward.trit h.bounds _ hi))
      (tri_digit (h.reverse_trit i hi.le)) hi' with he | ⟨he, _⟩ <;> simp [he]

/-- A nonzero incoming carry forces a difference of modulus at least three. -/
theorem large (i : ℕ) (hi : i < n) (hc : c i ≠ 0) : 3 ≤ ‖diff x y i‖ := by
  have hm := norm_sub_norm_le (4 * c i) (c (i + 1))
  rw [norm_mul, Complex.norm_ofNat, (tri_digit (h.forward.trit h.bounds i hi.le)).norm_eq_one hc,
    ← h.fwd i hi] at hm
  linarith [(tri_digit (h.forward.trit h.bounds _ hi)).norm_le_one]

/-- A zero incoming carry forces a difference of modulus at most one. -/
theorem small_diff (i : ℕ) (hi : i < n) (hc : c i = 0) : ‖diff x y i‖ ≤ 1 := by
  rw [h.fwd i hi, hc, mul_zero, zero_sub, norm_neg]
  exact (tri_digit (h.forward.trit h.bounds _ hi)).norm_le_one

/-- A difference of modulus two is forbidden, even at the last coefficient. -/
theorem not_two (i : ℕ) (hi : i < n) : ‖diff x y i‖ ≠ 2 := by
  by_cases hc : c i = 0
  · linarith [h.small_diff i hi hc]
  linarith [h.large i hi hc]

/-- Two nonzero forward carries cannot occur two positions apart. -/
theorem skip (i : ℕ) (hi : i + 2 ≤ n) (hc : c i ≠ 0) : c (i + 2) = 0 := by
  apply (h.bits (i + 1) hi).mpr
  by_contra he
  have hm := norm_sub_norm_le (4 * e (i + 1)) (e i)
  rw [norm_mul, Complex.norm_ofNat, (tri_digit (h.reverse_trit _ (by omega))).norm_eq_one he,
    ← h.rev i (by omega)] at hm
  have hd : ‖diff x y i‖ + ‖total x y i‖ ≤ 4 := diamond (h.left i) (h.right i)
  linarith [h.large i (by omega) hc, (tri_digit (h.reverse_trit i (by omega))).norm_le_one]

/-- Possible sums and differences at the second entry. -/
theorem second_entry (hn : 2 ≤ n) :
    c 2 ≠ 0 ∧ (diff x y 1 = 1 ∨ diff x y 1 = -1) ∧
      (total x y 1 = -1 ∨ total x y 1 = 3 ∨ total x y 1 = -5) := by
  obtain ⟨hd, hs, hc⟩ := h.initial hn (by decide)
  refine ⟨hc, ?_, ?_⟩
  · rcases (h.forward.trit h.bounds 2 hn).resolve_left hc with he | he <;> norm_num [hd, he]
  · rcases h.reverse_trit 2 hn with he | he | he <;> norm_num [hs, he]

/-- Squaring the second digit gives a difference that cannot come from a zero
following carry. The correction in the square identity may be zero or two. -/
theorem second_sq (hn : 2 ≤ n) {k : ℂ} (hi : k = 0 ∨ k = 1 ∨ k = -1)
    (hd : tr (x 1 ^ 2) - tr (y 1 ^ 2) = 4 * k) : False := by
  have aux {z : ℂ} (hz : Digit z) :
      tr z ^ 2 - tr (z ^ 2) = 0 ∨ tr z ^ 2 - tr (z ^ 2) = 2 := by
    by_cases h₀ : z = 0
    · simp [h₀]
    right; rw [tr_sq hz h₀]; ring
  have hh : diff x y 1 * total x y 1 - 4 * k = 0 ∨
      diff x y 1 * total x y 1 - 4 * k = 2 ∨
      diff x y 1 * total x y 1 - 4 * k = -2 := by
    rw [diff, total, mul_comm (_ - _) (_ + _), ← sq_sub_sq]
    rcases aux (h.left 1) with hl | hl <;> rcases aux (h.right 1) with hr | hr
    · left; linear_combination hl - hr + hd
    · right; right; linear_combination hl - hr + hd
    · right; left; linear_combination hl - hr + hd
    · left; linear_combination hl - hr + hd
  obtain ⟨_, hu, hv⟩ := h.second_entry hn
  rcases hu with hu | hu <;> rcases hv with hv | hv | hv <;>
    rcases hi with hi | hi | hi <;> norm_num [hu, hv, hi] at hh

/-- A full row has its first nontrivial square at four. -/
theorem quarter (hn : 4 ≤ n) (hx : x 3 = x 1 ^ 2) (hy : y 3 = y 1 ^ 2) : False := by
  have hc := h.skip 2 hn (h.second_entry (by omega)).1
  have hd := h.fwd 3 hn
  rw [diff, hx, hy, hc, sub_zero] at hd
  exact h.second_sq (by omega) (h.forward.trit h.bounds 3 (by omega)) hd

end Mixed

end

end TDCSG.Continuation.RealThermal

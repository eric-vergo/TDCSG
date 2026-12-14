/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RationalRowHalf
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import TDCSG.Continuation.DigitNormMixed

/-!
# Binary rigidity of character rows

The last entries at a common period are idempotents. After removing them, reflection
either preserves the modulus of the difference or exchanges the difference and sum
up to sign. In the second case only four entries in each direction are needed.
-/

@[expose] public section

namespace TDCSG.Continuation.RationalRow

open DigitNorm

noncomputable section

variable {N M k : ℕ}

/-- Coefficients of the ordinary generating series, starting with the value at one. -/
def row (χ : DirichletCharacter ℂ N) (i : ℕ) : ℂ := χ (↑(i + 1 : ℕ))

/-- Each coefficient is zero or a root of unity. -/
theorem row_digit (χ : DirichletCharacter ℂ N) (i : ℕ) : Digit (row χ i) :=
  Digit.mulChar _ _

/-- The constant coefficient of the shifted block is the value at one. -/
theorem row_zero (χ : DirichletCharacter ℂ N) : row χ 0 = 1 := by
  simp [row]

/-- The coefficient at four is the square of the coefficient at two. -/
theorem row_three (χ : DirichletCharacter ℂ N) : row χ 3 = row χ 1 ^ 2 := by
  unfold row
  rw [← map_pow, ← Nat.cast_pow]
  rfl

private theorem row_last (χ : DirichletCharacter ℂ N) (hk : N ∣ k + 1) :
    row χ k = 0 ∨ row χ k = 1 := by
  rw [row, (ZMod.natCast_eq_zero_iff _ _).mpr hk]
  have hi : χ 0 * (χ 0 - 1) = 0 := by rw [mul_sub, ← map_mul]; simp
  simpa [mul_eq_zero, sub_eq_zero] using hi

private theorem row_reverse (χ : DirichletCharacter ℂ N) (hk : N ∣ k + 1)
    (i : ℕ) (hi : i < k) : row χ (k - 1 - i) = χ (-1) * row χ i := by
  unfold row
  rw [← map_mul, neg_one_mul]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, show k - 1 - i + 1 + (i + 1) = k + 1 by omega]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hk

private theorem mixed_rows {x y : ℕ → ℂ} (hx : ∀ i, Digit (x i)) (hy : ∀ i, Digit (y i))
    (hx₀ : x 0 = 1) (hy₀ : y 0 = 1) (hx₃ : x 3 = x 1 ^ 2) (hy₃ : y 3 = y 1 ^ 2)
    (hk : 4 ≤ k) (h : block (x - y) (1 / 2) k = 0) (hr : block (x + y) 2 k = 0) :
    False := by
  apply mixed_contradiction (hx 1) (hy 1) (hx 2) (hy 2)
  · have hi := integral_prefix (fun i ↦ (hx i).isIntegral.add (hy i).isIntegral) hr hk
    convert hi using 1
    norm_num [block, Finset.sum_range_succ, hx₀, hy₀, hx₃, hy₃]
    ring
  · have ht := norm_prefix_lt (fun i ↦ norm_sub_le_two (hx i) (hy i)) h hk
    rw [show block (x - y) (1 / 2) 4 =
        (x 1 - y 1 + (x 2 - y 2) / 2 + (x 1 ^ 2 - y 1 ^ 2) / 4) / 2 by
      norm_num [block, Finset.sum_range_succ, hx₀, hy₀, hx₃, hy₃]
      ring, norm_div, Complex.norm_ofNat] at ht
    linarith

/-- Any common period of length at least five works, even for a modulus of one. -/
theorem half_rigid (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : N ∣ k + 1) (hM : M ∣ k + 1) (hk : 4 ≤ k)
    (h : block (row χ - row ψ) (1 / 2) (k + 1) = 0) :
    ∀ i < k + 1, row χ i = row ψ i := by
  have he : row χ k = row ψ k := by
    refine (last_eq_or_norm (row_digit χ) (row_digit ψ) h).resolve_right ?_
    rcases row_last χ hN with hx | hx <;> rcases row_last ψ hM with hy | hy <;>
      norm_num [hx, hy]
  rw [block_succ, Pi.sub_apply, he, sub_self, zero_mul, add_zero] at h
  have hs : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have ht : ψ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have hn : ‖χ (-1)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hs (by decide)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans ht.symm) with hp | hp
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · refine reflected_rigid (row_digit χ) (row_digit ψ) h ?_ i hi
      intro j hj
      rw [Pi.sub_apply, row_reverse χ hN j hj, row_reverse ψ hM j hj, ← hp, ← mul_sub,
        norm_mul, hn, one_mul, Pi.sub_apply]
    · exact he
  · exfalso
    apply mixed_rows (row_digit χ) (row_digit ψ) (row_zero χ) (row_zero ψ)
      (row_three χ) (row_three ψ) hk h
    apply reverse_zero (show χ (-1) ≠ 0 from norm_ne_zero_iff.mp (by rw [hn]; norm_num)) h
    intro j hj
    rw [Pi.sub_apply, row_reverse χ hN j hj, row_reverse ψ hM j hj, hp, Pi.add_apply]
    ring

end

end TDCSG.Continuation.RationalRow

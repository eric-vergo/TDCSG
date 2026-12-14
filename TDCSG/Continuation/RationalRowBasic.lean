/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.DigitNorm
import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Rational zeros of finite digit polynomials

A reduced denominator divides the last coefficient at a rational zero. For differences of
roots of unity and zeros, every denominator above two therefore permits exact recovery.
-/

@[expose] public section

open Finset

namespace TDCSG.Continuation.RationalRow

open DigitNorm

noncomputable section

/-- The first `n` coefficients, indexed from zero. -/
def block (f : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ := ∑ i ∈ range n, f i * z ^ i

/-- Split off the highest power. -/
theorem block_succ (f : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    block f z (n + 1) = block f z n + f n * z ^ n :=
  sum_range_succ _ _

/-- Concatenate a prefix and a shifted suffix. -/
theorem block_add (f : ℕ → ℂ) (z : ℂ) (n m : ℕ) :
    block f z (n + m) = block f z n + z ^ n * block (fun i ↦ f (n + i)) z m := by
  unfold block
  rw [sum_range_add, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ ↦ by rw [pow_add]; ring)

variable {f x y : ℕ → ℂ} {a b n : ℕ}

private theorem integral_scaled (hf : ∀ i, IsIntegral ℤ (f i)) (hb : b ≠ 0) (a n : ℕ) :
    IsIntegral ℤ ((b : ℂ) ^ n * block f ((a : ℂ) / b) (n + 1)) := by
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  induction n with
  | zero => simpa [block] using hf 0
  | succ n ih =>
    rw [block_succ _ _ (n + 1), mul_add,
      show (b : ℂ) ^ (n + 1) * (f (n + 1) * ((a : ℂ) / b) ^ (n + 1)) =
        f (n + 1) * a ^ (n + 1) by rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hb'],
      pow_succ' (b : ℂ), mul_assoc]
    exact ((isIntegral_natCast b).mul ih).add
      ((hf (n + 1)).mul ((isIntegral_natCast a).pow (n + 1)))

/-- A rational root forces divisibility by the reduced denominator among algebraic
integers. The last coefficient may be zero. -/
theorem integral_last (hf : ∀ i, IsIntegral ℤ (f i)) (hab : a.Coprime b) (hb : b ≠ 0)
    (h : block f ((a : ℂ) / b) (n + 1) = 0) : IsIntegral ℤ (f n / b) := by
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hi : IsIntegral ℤ ((a : ℂ) ^ n * (f n / b)) := by
    cases n with
    | zero =>
      have hz : f 0 = 0 := by simpa [block] using h
      simp [hz, isIntegral_zero]
    | succ n =>
      rw [block_succ] at h
      rw [show (a : ℂ) ^ (n + 1) * (f (n + 1) / b) =
          -((b : ℂ) ^ n * block f ((a : ℂ) / b) (n + 1)) by
        rw [eq_neg_of_add_eq_zero_left h, div_pow]
        field_simp; ring]
      exact (integral_scaled hf hb a n).neg
  obtain ⟨u, v, huv⟩ := (hab.pow_left n).isCoprime
  have he : (u : ℂ) * a ^ n + v * b = 1 := by exact_mod_cast huv
  rw [show f n / b = (u : ℂ) * (a ^ n * (f n / b)) + v * f n by
    field_simp; linear_combination -(f n) * he]
  exact ((isIntegral_intCast u).mul hi).add ((isIntegral_intCast v).mul (hf n))

/-- No character laws are needed when the reduced denominator exceeds two. -/
theorem block_rigid (hx : ∀ i, Digit (x i)) (hy : ∀ i, Digit (y i))
    (hab : a.Coprime b) (hb : 3 ≤ b)
    (h : block (x - y) ((a : ℂ) / b) n = 0) : ∀ i < n, x i = y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := integral_last (f := x - y) (fun i ↦ (hx i).isIntegral.sub (hy i).isIntegral)
      hab (by omega) h
    have hn := eq_of_integral_div (hx n) (hy n) hb hi
    rw [block_succ, Pi.sub_apply, hn, sub_self, zero_mul, add_zero] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h i hi
    · exact hn

end

end TDCSG.Continuation.RationalRow

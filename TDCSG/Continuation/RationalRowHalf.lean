/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RationalRowBasic

/-!
# Reflection and strict binary tails

For a difference of digit rows vanishing at one half, a first discrepancy must be
strictly smaller than two. A last discrepancy must have modulus two. Reflection of
the moduli rules out both. Reflection into a sum gives a different congruence.
-/

@[expose] public section

open Finset

namespace TDCSG.Continuation.RationalRow

open DigitNorm

variable {x y d s : ℕ → ℂ} {n k : ℕ}

private theorem norm_block_lt (hd : ∀ i, ‖d i‖ ≤ 2) (n : ℕ) :
    ‖block d (1 / 2) n‖ < 4 := by
  induction n generalizing d with
  | zero => norm_num [block]
  | succ n ih =>
    have he : block d (1 / 2) (n + 1) =
        1 / 2 * block (fun i ↦ d (i + 1)) (1 / 2) n + d 0 := by
      unfold block
      rw [sum_range_succ', mul_sum, pow_zero, mul_one]
      exact congrArg (· + _) (sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring)
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith [ih (d := fun i ↦ d (i + 1)) (fun i ↦ hd (i + 1)), hd 0]

/-- At a binary zero the finite suffix gives a strict bound for every prefix. -/
theorem norm_prefix_lt (hd : ∀ i, ‖d i‖ ≤ 2) (h : block d (1 / 2) n = 0) (hk : k ≤ n) :
    ‖block d (1 / 2) k‖ < (1 / 2 : ℝ) ^ k * 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [block_add] at h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_pow, norm_div, norm_one,
    Complex.norm_ofNat]
  exact mul_lt_mul_of_pos_left (norm_block_lt (fun i ↦ hd (k + i)) m) (by positivity)

/-- The diameter of the digit alphabet is at most two. -/
theorem norm_sub_le_two (hx : Digit (x k)) (hy : Digit (y k)) : ‖(x - y) k‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [hx.norm_le_one, hy.norm_le_one])

/-- At a binary zero, the last coefficient is either zero or has modulus two. -/
theorem last_eq_or_norm (hx : ∀ i, Digit (x i)) (hy : ∀ i, Digit (y i))
    (h : block (x - y) (1 / 2) (n + 1) = 0) :
    x n = y n ∨ ‖(x - y) n‖ = 2 := by
  have hi : IsIntegral ℤ ((x n - y n) / 2) := by
    have hm := integral_last (a := 1) (b := 2) (f := x - y) (n := n)
      (fun i ↦ (hx i).isIntegral.sub (hy i).isIntegral) (by decide) (by decide)
    norm_num at hm
    exact hm h
  rcases eq_or_neg_of_integral_half (hx n) (hy n) hi with he | ⟨he, hn⟩
  · exact Or.inl he
  right
  rw [Pi.sub_apply, show y n = -x n by rw [he, neg_neg], sub_neg_eq_add, ← two_mul,
    norm_mul, hn, Complex.norm_ofNat, mul_one]

private theorem prefix_zero (h : block d (1 / 2) n = 0) (hk : k ≤ n)
    (hz : ∀ i, k ≤ i → i < n → d i = 0) : block d (1 / 2) k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : block (fun i ↦ d (k + i)) (1 / 2) m = 0 :=
    sum_eq_zero fun i hi ↦ mul_eq_zero_of_left (hz (k + i) (by omega)
      (Nat.add_lt_add_left (mem_range.mp hi) k)) _
  rwa [block_add, hm, mul_zero, add_zero] at h

/-- Reflection in modulus suffices for binary rigidity. -/
theorem reflected_rigid (hx : ∀ i, Digit (x i)) (hy : ∀ i, Digit (y i))
    (h : block (x - y) (1 / 2) n = 0)
    (hr : ∀ i < n, ‖(x - y) (n - 1 - i)‖ = ‖(x - y) i‖) :
    ∀ i < n, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hz : block (x - y) (1 / 2) i = 0 := sum_eq_zero fun j hj ↦ by
      have hj' := mem_range.mp hj
      rw [Pi.sub_apply, ih j hj' (by omega), sub_self, zero_mul]
    have ht := norm_prefix_lt (fun j ↦ norm_sub_le_two (hx j) (hy j)) h hi
    rw [block_succ, hz, zero_add, norm_mul, norm_pow, norm_div, norm_one,
      Complex.norm_ofNat, pow_succ, mul_assoc _ (1 / 2 : ℝ) 4, mul_comm _ ((1 / 2 : ℝ) ^ i)] at ht
    have hl : block (x - y) (1 / 2) (n - 1 - i + 1) = 0 := by
      apply prefix_zero h (by omega)
      intro j hj hj'
      apply norm_eq_zero.mp
      rw [← hr j hj', Pi.sub_apply, ih _ (by omega) (by omega), sub_self, norm_zero]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    change ‖(x - y) i‖ = 0
    rw [← hr i hi]
    rcases last_eq_or_norm hx hy hl with he | he
    · rw [Pi.sub_apply, he, sub_self, norm_zero]
    rw [hr i hi] at he
    rw [he] at ht
    linarith

/-- Reversing a vanishing binary block yields a zero at two. -/
theorem reverse_zero {e : ℂ} (he : e ≠ 0) (h : block d (1 / 2) n = 0)
    (hr : ∀ i < n, d (n - 1 - i) = e * s i) : block s 2 n = 0 := by
  apply (mul_eq_zero.mp (show e * block s 2 n = 0 from ?_)).resolve_left he
  calc
    e * block s 2 n = 2 ^ (n - 1) * block d (1 / 2) n := by
      unfold block
      rw [← sum_range_reflect (fun i ↦ d i * (1 / 2 : ℂ) ^ i) n, mul_sum, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      rw [hr i hi', div_pow, one_pow, show n - 1 = i + (n - 1 - i) by omega]
      rw [show i + (n - 1 - i) - i = n - 1 - i by omega, pow_add]
      field_simp
    _ = 0 := by rw [h, mul_zero]

/-- At a zero of the reversed block, its first `k` terms sum to a multiple of `2 ^ k`. -/
theorem integral_prefix (hs : ∀ i, IsIntegral ℤ (s i)) (h : block s 2 n = 0) (hk : k ≤ n) :
    IsIntegral ℤ (block s 2 k / 2 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [block_add] at h
  rw [eq_neg_of_add_eq_zero_left h, neg_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ^ k ≠ 0)]
  apply IsIntegral.neg
  unfold block
  have h₂ : IsIntegral ℤ (2 : ℂ) := by simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 2)
  exact IsIntegral.sum _ fun i _ ↦
    (hs _).mul (h₂.pow i)

end TDCSG.Continuation.RationalRow

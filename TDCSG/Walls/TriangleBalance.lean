/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing dyadic error estimates
-/

public section

namespace TDCSG.Walls.TriangleFilter

/-- A dyadic estimate with mass term of order `-d` and residual term of order `1`
gives a power bound without needing to divide by the residual. -/
theorem balance {d : ℕ} (hd : 0 < d) {x M ε C : ℝ} (hx : 0 ≤ x) (hm : x ≤ M)
    (he : 0 ≤ ε) (hc : 0 < C)
    (h : ∀ k : ℕ, x ≤ C * (M / ((2 : ℝ) ^ k) ^ d + (2 : ℝ) ^ k * ε)) :
    x ^ (d + 1) ≤ ((2 * C) ^ d * 2 ^ (d + 1) * (C + 1)) * M * ε ^ d := by
  have hM := hx.trans hm
  rcases hx.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_pow (Nat.succ_ne_zero _)]
    positivity
  have hratio : 1 ≤ 2 * (C + 1) * M / x := by
    rw [le_div_iff₀ hpos]
    nlinarith
  obtain ⟨k, low, high⟩ := exists_nat_pow_near hratio
    (show (1 : ℝ) < 2 ^ d from one_lt_pow₀ (by norm_num) hd.ne')
  rw [le_div_iff₀ hpos, pow_right_comm] at low
  rw [div_lt_iff₀ hpos, pow_right_comm] at high
  let N : ℝ := 2 ^ (k + 1)
  have hN : 0 < N := by unfold N; positivity
  have hsmall : 2 * C * (M / N ^ d) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm x]
    change 2 * (C + 1) * M < N ^ d * x at high
    linarith
  have hx' : x ≤ 2 * C * N * ε := by
    have hk : x ≤ C * (M / N ^ d + N * ε) := h (k + 1)
    linarith
  have hlarge : N ^ d * x ≤ 2 ^ (d + 1) * (C + 1) * M := by
    unfold N
    rw [pow_succ, mul_pow, mul_right_comm, pow_succ]
    exact (mul_le_mul_of_nonneg_right low (by positivity : (0 : ℝ) ≤ 2 ^ d)).trans_eq
      (by ring)
  calc
    x ^ (d + 1) = x ^ d * x := pow_succ _ _
    _ ≤ (2 * C * N * ε) ^ d * x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' d) hx
    _ = (2 * C) ^ d * (N ^ d * x) * ε ^ d := by rw [mul_pow, mul_pow]; ring
    _ ≤ (2 * C) ^ d * (2 ^ (d + 1) * (C + 1) * M) * ε ^ d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlarge (by positivity))
        (by positivity)
    _ = _ := by ring

end TDCSG.Walls.TriangleFilter

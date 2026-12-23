/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.MahlerHeight
import TDCSG.Continuation.MahlerTail

/-!
# Controls for heights on the power orbit
-/

namespace MahlerHeightChecks

open Filter Polynomial TDCSG.Continuation.Mahler

/-- The second coordinate yields the nonzero alternative for a negative remainder. -/
theorem dyadic_negative :
    ∃ H : ℝ, 1 < H ∧ ∀ᶠ k : ℕ in atTop,
      1 ≤ |trail 2 X (1 / 2) (-1) k| * H ^ (2 ^ k) := by
  have hx : IsAlgebraic ℚ (1 / 2 : ℝ) := by
    simpa using (isAlgebraic_ratCast ℚ (1 / 2) : IsAlgebraic ℚ (_ : ℝ))
  have hy : IsAlgebraic ℚ (-1 : ℝ) := by
    simpa using (isAlgebraic_ratCast ℚ (-1) : IsAlgebraic ℚ (_ : ℝ))
  obtain ⟨H, hH, h⟩ := power_bound 2 (by decide) X _ _ hx hy
  have hd : ∀ j, ((X : (ℚ[X])[X]).coeff j).natDegree ≤ 1 := by
    intro j
    rw [coeff_X]
    split <;> simp
  refine ⟨H, hH, ?_⟩
  filter_upwards [h 1 (by decide) X (by simp) hd] with k hk
  have hu : trail 2 X (1 / 2) (-1) k < 0 := by
    simp only [trail, aeval_X]
    apply sub_neg.mpr
    exact lt_of_lt_of_le (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  simpa only [eval₂_X, hu.ne, false_or, one_mul] using hk

/-- A nonzero test polynomial can have zero samples at every step. -/
theorem exact_zero (k : ℕ) :
    X - C (X : ℚ[X]) ≠ 0 ∧
      (X - C X : (ℚ[X])[X]).eval₂ (aeval ((1 / 2 : ℝ) ^ 2 ^ k)).toRingHom
        (trail 2 (X - X ^ 2) (1 / 2) (1 / 2) k) = 0 := by
  refine ⟨X_sub_C_ne_zero _, ?_⟩
  have he : (X - X ^ 2 : ℚ[X]) = X - X.comp (X ^ 2) := by rw [X_comp]
  rw [trail_coboundary he, eval₂_sub, eval₂_X, eval₂_C]
  simp

/-- The exponent `d * b ^ k` occurs exactly already for the first coordinate. -/
theorem monomial (d k : ℕ) :
    (C (X ^ d : ℚ[X])).eval₂ (aeval ((1 / 2 : ℝ) ^ 2 ^ k)).toRingHom
      (trail 2 X (1 / 2) 1 k) = (1 / 2 : ℝ) ^ (d * 2 ^ k) := by
  rw [eval₂_C, mul_comm d, pow_mul]
  simp

/-- No single starting index works for unrestricted coefficients, even in bidegree at most one. -/
theorem small_coefficient (H : ℝ) (hH : 1 < H) (k : ℕ) :
    ∃ P : (ℚ[X])[X], P.natDegree ≤ 1 ∧ (∀ j, (P.coeff j).natDegree ≤ 1) ∧
      let z := P.eval₂ (aeval ((1 / 2 : ℝ) ^ 2 ^ k)).toRingHom (trail 2 X (1 / 2) 1 k)
      z ≠ 0 ∧ |z| * H ^ (1 * 2 ^ k) < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (H ^ 2 ^ k)
  have hpos : (0 : ℝ) < n := lt_trans (pow_pos (by linarith) _) hn
  refine ⟨C (C (n : ℚ)⁻¹), by simp, fun j ↦ ?_, ?_⟩
  · rw [coeff_C]
    split <;> simp
  simp only [eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
    map_inv₀, map_natCast, one_mul, abs_inv, abs_of_pos hpos]
  exact ⟨inv_ne_zero hpos.ne', (inv_mul_lt_one₀ hpos).mpr hn⟩

end MahlerHeightChecks

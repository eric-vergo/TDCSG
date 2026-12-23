/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Height, separation and irrationality tests for exponential correlations -/

set_option autoImplicit false

open TDCSG.Continuation.PrincipalFloor Polynomial

namespace TDCSG.Physics.ExponentialGram.Controls

/-- Two distinct sites can have entirely rational entries, including a denominator of two. -/
theorem opposite :
    Function.Injective ![(-1 : ℝ), 1] ∧
      ∀ i j : Fin 2, ∃ z : ℤ,
        (2 : ℝ) * Real.exp (Real.log 2 * ![(-1 : ℝ), 1] i * ![(-1 : ℝ), 1] j) = z := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    · exact ⟨4, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩

/-- Coincident sites allow arbitrarily many labels, despite positive scale. -/
theorem repeated (n : ℕ) : ∃ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) ∧
    ∀ i j, ∃ z : ℤ, (2 : ℝ) * Real.exp (Real.log 2 * x i * x j) = z := by
  exact ⟨fun _ ↦ 0, by simp, fun _ _ ↦ ⟨2, by simp⟩⟩

/-- A zero scale eliminates the obstruction even with different locations. -/
theorem zero_scale (x : Fin 1000 → ℝ) :
    ∀ i j, ¬ Irrational (Real.exp (0 * x i * x j)) := by
  simp

/-- At one bit of height, 57 distinct sites already obstruct denominator two. -/
theorem obstruction {x : Fin 57 → ℝ} (hi : Function.Injective x) (hx : ∀ i, |x i| ≤ 1) :
    ¬ ∀ i j, ∃ z : ℤ, (2 : ℝ) * Real.exp (Real.log 2 * x i * x j) = z := by
  intro hz
  have hc := card_le (t := 1) (D := 2) (by decide) (by decide) (by decide)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by rw [Real.exp_log (by norm_num)]; norm_num)
    hi hx (by simpa using hz)
  norm_num at hc

/-- Five coefficient bits give nine bits of simultaneous cancellation on an entire interval. -/
theorem interval {ι : Type*} [Fintype ι] {x : ι → ℝ} (hn : Fintype.card ι = 908)
    (hx : ∀ i, |x i| ≤ 1) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |a i| < 32) ∧
      ∀ y : ℝ, |y| ≤ 1 → |∑ i, (a i : ℝ) * Real.exp (Real.log 2 * x i * y)| < 1 / 512 := by
  obtain ⟨a, ha, hb, hc⟩ := exists_small_columns (t := 5) (p := 9)
    (y := fun y : {y : ℝ // |y| ≤ 1} ↦ y.val) (by decide) (by decide)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by rw [Real.exp_log (by norm_num)]; norm_num)
    hx (fun y ↦ y.property)
    (by norm_num [hn]) (by norm_num [hn])
  refine ⟨a, ha, ?_, fun y hy ↦ ?_⟩
  · simpa only [show (2 : ℤ) ^ 5 = 32 by norm_num] using hb
  · simpa only [show (2 : ℝ) ^ 9 = 512 by norm_num] using hc ⟨y, hy⟩

/-- A dependent triple can give rational entries at every power. -/
theorem dependent : ∀ j : ℕ, ¬ Irrational (Real.exp (Real.log 2 * (1 : ℝ) ^ j)) := by
  intro j
  rw [one_pow, mul_one, Real.exp_log (by norm_num)]
  exact fun h ↦ h ⟨2, by norm_num⟩

/-- The principal tie threshold from continuation supplies an actual independent triple. -/
theorem independent : LinearIndependent ℚ ![(1 : ℝ), threshold, threshold ^ 2] := by
  have h := (basisMonomials ℚ).linearIndependent.map'
    (aeval threshold).toLinearMap (LinearMap.ker_eq_bot.mpr
      (transcendental_iff_injective.mp transcendental_threshold))
  convert h.comp Fin.val (Fin.val_injective (n := 3)) using 1
  funext i
  fin_cases i <;> simp [coe_basisMonomials, monomial_one_right_eq_X_pow]

/-- Both tests work at the threshold. The zeroth power gives the rational value two. -/
theorem threshold_readings :
    (∃ j : ℕ, j ≤ 4 ∧ Irrational (Real.exp (Real.log 2 * threshold ^ j))) ∧
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ Irrational (Real.exp (Real.log 2 * threshold ^ j))) := by
  have ht := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨irrational_pow ht independent, ?_⟩
  obtain ⟨j, hj, hi⟩ := irrational_pow_le_three ht independent
  refine ⟨j, ?_, hj, hi⟩
  by_contra! h
  have he : j = 0 := by omega
  rw [he, pow_zero, mul_one, Real.exp_log (by norm_num)] at hi
  exact hi ⟨2, by norm_num⟩

end TDCSG.Physics.ExponentialGram.Controls

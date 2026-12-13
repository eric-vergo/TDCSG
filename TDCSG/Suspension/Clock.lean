/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Letter time over a rotation

For a normalized starting point, summing the roof gives
`clock a b τ x n = n * a + b * ⌊x + n * τ⌋`.
Equivalently, subtracting the transfer function `b * x` at departure and adding it
at arrival converts the elapsed letter time into `n * (a + b * τ)`.
-/

@[expose] public section

namespace TDCSG.Suspension

/-- Letter count per chord step, with surcharge `b` per seam crossing. -/
noncomputable def roof (a b τ x : ℝ) : ℝ := a + b * ⌊x + τ⌋

/-- Total letter count over the first `n` steps. -/
noncomputable def clock (a b τ x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, roof a b τ (Int.fract (x + i * τ))

/-- The correction uses the half-open real coordinate. -/
theorem roof_phase (a b τ x : ℝ) :
    roof a b τ x - b * x = a + b * τ - b * Int.fract (x + τ) := by
  unfold roof Int.fract
  ring

/-- The phase correction telescopes at every finite time. -/
theorem clock_phase (a b τ : ℝ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    clock a b τ x n - b * x = n * (a + b * τ) - b * Int.fract (x + n * τ) := by
  induction n with
  | zero => simp [clock, Int.fract_eq_self.mpr hx]
  | succ n ih =>
    rw [clock, Finset.sum_range_succ, ← clock, Nat.cast_succ, add_mul _ _ τ, one_mul, ← add_assoc x,
      ← Int.fract_fract_add (x + n * τ)]
    linear_combination ih + roof_phase a b τ (Int.fract (x + n * τ))

/-- The integer part counts every crossing, including exact hits. -/
theorem clock_eq (a b τ : ℝ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    clock a b τ x n = n * a + b * ⌊x + n * τ⌋ := by
  have h := clock_phase a b τ hx n
  unfold Int.fract at h
  linear_combination h

/-- The number of excess or missing letters is strictly less than one surcharge. -/
theorem clock_discrepancy (a τ : ℝ) {b x : ℝ} (hb : 0 < b) (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    |clock a b τ x n - n * (a + b * τ)| < b := by
  have h : clock a b τ x n - n * (a + b * τ) = b * (x - Int.fract (x + n * τ)) := by
    linear_combination clock_phase a b τ hx n
  rw [h, abs_mul, abs_of_pos hb]
  apply mul_lt_of_lt_one_right hb
  rw [abs_lt]
  constructor
  · linarith [hx.1, Int.fract_lt_one (x + n * τ)]
  · linarith [hx.2, Int.fract_nonneg (x + n * τ)]

end TDCSG.Suspension

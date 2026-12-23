/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.ReciprocalGridArithmetic
import TDCSG.Continuation.ReciprocalGridNoise

/-!
# Exact checks for the raw exit test

Run `lake env lean scripts/continuation/ReciprocalGrid.lean` after building the two imports.
The collision concerns grid support. The equal-weight grid law itself fails
the sine test. The six-bin reciprocal law has a different midpoint weight.
-/

open TDCSG.Continuation.ReciprocalGrid MeasureTheory Real

namespace ReciprocalGridChecks

noncomputable section

private def roots : List ℝ := [17 / 8, 17 / 8, 1]

/-- The first three cleared samples and the known constant. -/
private def modes (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | 2 => 2 * x ^ 2 - 1
  | 3 => 4 * x ^ 3 - 3 * x
  | _ => 0

private def grid (j : ℕ) : ℝ := (modes 1 j + modes (17 / 8) j) / 2

private def other (j : ℕ) : ℝ :=
  (81 * modes (5 / 4) j + 25 * modes (103 / 40) j) / 106

example : ∀ j : ℕ, j ≤ 2 → grid j = other j := by
  intro j hj
  interval_cases j <;> norm_num [grid, other, modes]

example : decode grid roots 0 = 0 ∧ 0 < decode other roots 0 := by
  norm_num [decode, roots, grid, other, modes]

example : recover grid roots (17 / 8) = 1 / 2 ∧ recover grid roots 1 = 1 / 2 := by
  norm_num [recover, factors, dropRoot, roots, decode, grid, modes]

example : ¬Fixed 3 (fun i ↦ if i = 1 then 1 else 1 / 2) := by
  rw [fixed_three_iff]
  norm_num
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

example : Fixed 3 (fun i ↦ twelve (2 * i + 1)) :=
  (six_bins_iff (by norm_num [twelve, chi, TDCSG.Physics.ReturnClock.singleCoefficient,
    TDCSG.Physics.ReturnClock.alternating]) twelve_add twelve_even).mpr rfl

example (L h : ℝ) (hL : 0 < L) (hh : 0 < h) :
    decode (data (Measure.dirac (1 / 2)) L h) (nodes 1 L h) 0 = 0 := by
  rw [test_iff hL hh (by simp; norm_num)]
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact ⟨0, by decide, by norm_num⟩

example (L h : ℝ) (hL : 0 < L) (hh : 0 < h) :
    decode (data (Measure.dirac (1 / 2)) L h) (nodes 4 L h) 0 ≠ 0 := by
  rw [Ne, test_iff hL hh (by simp; norm_num)]
  rw [ae_dirac_eq, Filter.eventually_pure, OnGrid]
  rintro ⟨i, hi, he⟩
  interval_cases i <;> norm_num at he

end

end ReciprocalGridChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.AnonymousStrideDoubling
import TDCSG.Continuation.AnonymousStrideFactors

/-!
# Exact controls for an anonymous stride block

The period tests use the public coefficient theorems. The small integer and
rational comparisons use residue tables, independently of analytic continuation.
-/

open TDCSG.Continuation.AnonymousStride TDCSG.Continuation.StableStride
open TDCSG.Continuation.StrideMellin

private def quadratic (p n : ℕ) : ℤ :=
  if n % p = 0 then 0
  else if (List.range p).any (fun u ↦ (u * u) % p == n % p) then 1 else -1

private def signFour (n : ℕ) : ℤ := if n % 4 = 1 then 1 else -1

private def signEight (n : ℕ) : ℤ := if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

-- The full and partial sixfold extensions, scaled by two.
private def twiceSix (keepSign : Bool) (j : ℕ) : ℤ :=
  if j % 3 = 0 then 0
  else if j % 2 = 1 then (if j % 3 = 1 then 2 else 0)
  else 1 + (if keepSign then quadratic 3 j else 0)

private def block (n : ℕ) (a : ℕ → ℤ) : List ℤ :=
  (List.range n).map fun j ↦ a (j + 1)

example : block 6 (twiceSix false) = [2, 1, 0, 1, 0, 0] := by decide

example : block 6 (twiceSix true) = [2, 0, 0, 2, 0, 0] := by decide

example : ¬Function.Periodic (row (zeroExtension 6) 1) 3 := by
  rw [doubled_period_iff (zero_extends 6) 1 (by decide : 6 = 2 * 3) (by decide : Odd 3)]
  have hn : ¬IsUnit (1 + ((3 : ℕ) : ZMod 6)) := by decide
  have hz : zeroExtension 6 (1 + ((3 : ℕ) : ZMod 6)) = 0 := by
    change (if IsUnit (1 + ((3 : ℕ) : ZMod 6))
        then action (ZMod 6) (1 + ((3 : ℕ) : ZMod 6)) else 0) = 0
    rw [ite_eq_right hn]
  rw [hz]
  intro h
  have hv := congrArg (fun T : Module.End ℂ (Space (ZMod 6)) ↦ T (fun _ ↦ 1) 1) h
  norm_num at hv

-- At 14 the surviving lines at two have equal eigenvalues, but distinct tested entries.
example : quadratic 7 2 = 1 ∧ ((1 - quadratic 7 2 * quadratic 7 3 : ℤ) : ℚ) / 6 =
    1 / 3 := by
  have h₂ : quadratic 7 2 = 1 := by decide
  have h₃ : quadratic 7 3 = -1 := by decide
  norm_num [h₂, h₃]

-- At 24 the surviving signs at three have equal eigenvalues and different weights at five.
example : signFour 3 = -1 ∧ signEight 3 = -1 ∧
    ((signFour 3 * signFour 5 - signEight 3 * signEight 5 : ℤ) : ℚ) / 8 =
      -(1 / 4) := by norm_num [signFour, signEight]

-- Exact local-factor alias at one with optional primes two and three at level 66.
example : quadratic 11 2 = -1 ∧ quadratic 11 3 = 1 ∧
    (1 - (quadratic 11 2 : ℚ) / 2) * (1 - (quadratic 11 3 : ℚ) / 3) = 1 := by
  have h₂ : quadratic 11 2 = -1 := by decide
  have h₃ : quadratic 11 3 = 1 := by decide
  norm_num [h₂, h₃]

example : 0 < -Real.log 2 / 3 + Real.log 3 / 2 := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₃ := Real.log_lt_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 3 by norm_num)
  linarith

#print axioms entry_recover
#print axioms recover_same_level
#print axioms reduced_period
#print axioms different_level
#print axioms doubled_period_iff
#print axioms doubling_correction
#print axioms recover_reduction
#print axioms clear_local_factors
#print axioms local_denominator_ne_zero
#print axioms line_eq_zero_iff
#print axioms line_one_ne_zero
#print axioms determinant_residue_ne_zero
#print axioms extract_single_factor

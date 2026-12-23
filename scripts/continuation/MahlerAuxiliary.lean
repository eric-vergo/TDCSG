/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.MahlerAuxiliary

/-!
# Tests for the auxiliary polynomial and its limiting order
-/

namespace MahlerAuxiliaryChecks

open Polynomial TDCSG.Continuation.Mahler

/-- The quadratic order holds for the actual polynomial of partial samples. -/
theorem partial_samples (b d : ℕ) (r : ℚ[X]) :
    ∃ P : (ℚ[X])[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ j, (P.coeff j).natDegree ≤ d) ∧
      X ^ (d ^ 2) ∣ P.eval (partialSum b r (d ^ 2)) := by
  apply auxiliary
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self d) (by decide)

/-- In bidegree one the monomial `XY` attains order three at `Y = X²`. -/
theorem order_three :
    ∃ P : (ℚ[X])[X], P ≠ 0 ∧ P.natDegree ≤ 1 ∧ (∀ j, (P.coeff j).natDegree ≤ 1) ∧
      X ^ 3 ∣ P.eval (X ^ 2) := by
  refine ⟨C X * X, by simp, by simp, ?_, ?_⟩
  · intro j
    rw [coeff_C_mul, coeff_X]
    split <;> simp
  · simp [pow_succ']

/-- Order four at the same substitution would force the zero polynomial. -/
theorem no_order_four :
    ¬∃ P : (ℚ[X])[X], P ≠ 0 ∧ P.natDegree ≤ 1 ∧ (∀ j, (P.coeff j).natDegree ≤ 1) ∧
      X ^ 4 ∣ P.eval (X ^ 2) := by
  rintro ⟨P, hP, hd, hc, he⟩
  exact hP (auxiliary_sharp hd hc he)

/-- With `Y = X` instead, even a linear relation vanishes to every order. -/
theorem all_orders (L : ℕ) :
    ∃ P : (ℚ[X])[X], P ≠ 0 ∧ P.natDegree ≤ 1 ∧ (∀ j, (P.coeff j).natDegree ≤ 1) ∧
      X ^ L ∣ P.eval X := by
  refine ⟨X - C X, X_sub_C_ne_zero _, by simp, ?_, by simp⟩
  intro j
  rw [coeff_sub, coeff_X, coeff_C]
  split <;> split <;> simp_all

end MahlerAuxiliaryChecks

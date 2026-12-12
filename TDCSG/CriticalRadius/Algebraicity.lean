/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import TDCSG.CriticalRadius.AlgebraicityStatement
public import TDCSG.CriticalRadius.Five
public import TDCSG.CriticalRadius.Statements
public import TDCSG.Finiteness

/-!
# Algebraicity of the critical radius in known cases

An order with no radius giving an infinite group has critical radius zero. The critical radii
for orders 5, 8, 10, and 12 satisfy monic quartic polynomials over the rationals.
-/

@[expose] public section

open Polynomial
open scoped goldenRatio Real

namespace TDCSG.CriticalRadius

/-- Orders with no infinite group have critical radius zero. -/
theorem criticalRadius_eq_zero_of_not_nonempty {n : ℕ} (h : ¬ (infiniteRadii n).Nonempty) :
    criticalRadius n = 0 := by
  rw [criticalRadius, Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

/-- The critical radius of an order with no infinite group is algebraic. -/
theorem isAlgebraic_criticalRadius_of_not_nonempty {n : ℕ} (h : ¬ (infiniteRadii n).Nonempty) :
    IsAlgebraic ℚ (criticalRadius n) := by
  rw [criticalRadius_eq_zero_of_not_nonempty h]
  exact isAlgebraic_zero

/-- It suffices to prove algebraicity for orders admitting a radius with an infinite group. -/
theorem algebraicity_iff_of_nonempty : Algebraicity ↔ AlgebraicityOfNonempty := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  by_cases hn : (infiniteRadii n).Nonempty
  · exact h n hn
  · exact isAlgebraic_criticalRadius_of_not_nonempty hn

/-- At orders `0, 1, 2, 3, 4, 6`, the group is finite for every radius. -/
theorem infiniteRadii_eq_empty_of_mem_small_orders {n : ℕ}
    (hn : n ∈ ({0, 1, 2, 3, 4, 6} : Finset ℕ)) : infiniteRadii n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro r hr
  apply not_finite_iff_infinite.2 hr
  rcases Finset.mem_insert.mp hn with rfl | hn
  · rw [GG_eq_bot_of_eq_one (diskPerm_zero _ _) (diskPerm_zero _ _)]
    infer_instance
  · exact finite_GG (by simpa only [Nat.lcm_self] using hn) r r

/-- At orders `0, 1, 2, 3, 4, 6`, the critical radius is zero and therefore algebraic. -/
theorem isAlgebraic_criticalRadius_of_mem_small_orders {n : ℕ}
    (hn : n ∈ ({0, 1, 2, 3, 4, 6} : Finset ℕ)) : IsAlgebraic ℚ (criticalRadius n) :=
  isAlgebraic_criticalRadius_of_not_nonempty
    (Set.not_nonempty_iff_eq_empty.mpr (infiniteRadii_eq_empty_of_mem_small_orders hn))

/-- The fivefold critical radius satisfies a monic quartic with integer coefficients. -/
theorem criticalRadius_five_polynomial :
    criticalRadius 5 ^ 4 - 7 * criticalRadius 5 ^ 2 + 11 = 0 := by
  rw [criticalRadius_five, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
    Real.sq_sqrt (by linarith [Real.goldenRatio_pos])]
  linear_combination Real.goldenRatio_sq

/-- The fivefold critical radius `√(3 + φ)` is algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_five : IsAlgebraic ℚ (criticalRadius 5) := by
  refine ⟨X ^ 4 - C 7 * X ^ 2 + C 11, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : ℚ[X] ↦ p.coeff 4) h
    norm_num [coeff_X_pow, coeff_C_mul] at this
  · simpa only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] using
      criticalRadius_five_polynomial


private theorem isAlgebraic_of_quartic {x : ℝ} (a b : ℚ)
    (hx : x ^ 4 - (a : ℝ) * x ^ 2 + b = 0) : IsAlgebraic ℚ x := by
  refine ⟨X ^ 4 - C a * X ^ 2 + C b, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : ℚ[X] ↦ p.coeff 4) h
    norm_num [coeff_X_pow, coeff_C_mul] at this
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    exact hx

/-- The critical radius at matching order eight is algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_eight : IsAlgebraic ℚ (criticalRadius 8) := by
  refine isAlgebraic_of_quartic 20 50 ?_
  have hrad : 0 ≤ 10 - 5 * √(2 : ℝ) := by linarith [Eight.sqrt_two_bounds.2]
  push_cast
  rw [show (criticalRadius 8) ^ 4 = ((criticalRadius 8) ^ 2) ^ 2 by ring,
    criticalRadius_eight, Real.sq_sqrt hrad]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The critical radius at matching order ten is algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_ten : IsAlgebraic ℚ (criticalRadius 10) := by
  refine isAlgebraic_of_quartic 7 11 ?_
  push_cast
  rw [show (criticalRadius 10) ^ 4 = ((criticalRadius 10) ^ 2) ^ 2 by ring,
    criticalRadius_ten, Real.sq_sqrt (by linarith [Real.goldenRatio_lt_two])]
  nlinarith only [Real.goldenRatio_sq]

/-- The critical radius at matching order twelve is algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_twelve : IsAlgebraic ℚ (criticalRadius 12) := by
  refine isAlgebraic_of_quartic 80 148 ?_
  have hrad : 0 ≤ 40 - 22 * √(3 : ℝ) := by linarith [Twelve.sqrt_three_bounds.2]
  push_cast
  rw [show (criticalRadius 12) ^ 4 = ((criticalRadius 12) ^ 2) ^ 2 by ring,
    criticalRadius_twelve, Real.sq_sqrt hrad]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end TDCSG.CriticalRadius

end

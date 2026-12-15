/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Checks for the finite Mahler coefficient-chain test
-/

namespace MahlerChainChecks

open Polynomial TDCSG.Continuation.Mahler

private theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num

private theorem half_algebraic : IsAlgebraic ℚ (1 / 2 : ℝ) := by
  simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ)

/-- Checking only chain heads in the support would miss the coefficient at exponent two. -/
theorem absent_head_computation : chainTestUpTo 2 2 (fun n ↦ [0, 0, 1][n]?.getD 0) = false := by
  simp [chainTestUpTo, chainSumUpTo, Fin.forall_fin_succ, Finset.sum_range_succ]

/-- The absent chain head detects a transcendental reading at a rational argument. -/
theorem absent_head_value : Transcendental ℚ (weighted 2 (X ^ 2) (1 / 2 : ℝ)) := by
  have hr : (X ^ 2 : ℚ[X]).coeff 0 = 0 := by simp [coeff_X_pow]
  intro ha
  have h := (isAlgebraic_weighted_iff_chainTest (by decide) hr half_mem half_algebraic).mp ha
  have hc := (chainTest_eq_true_iff (by decide)).mp h 1 (by decide) (by decide)
  norm_num [chainCoeff, chainSumUpTo, Finset.sum_range_succ, coeff_X_pow] at hc
  exact hc (show 1 < 3 by decide) (by decide)

/-- Exponents two and eight cancel along the chain starting at the absent exponent one. -/
theorem internal_chain_cancellation :
    chainTestUpTo 2 8 (fun n ↦ if n = 2 then 1 else if n = 8 then -1 else 0) = true := by
  simp [chainTestUpTo, chainSumUpTo, Fin.forall_fin_succ, Finset.sum_range_succ]

/-- Base six is handled by the same rational table computation. -/
theorem composite_computation :
    chainTestUpTo 6 6 (fun n ↦ [0, 1, 0, 0, 0, 0, -1][n]?.getD 0) = true := by
  simp [chainTestUpTo, chainSumUpTo, Fin.forall_fin_succ, Finset.sum_range_succ]

/-- A vanishing rational summand passes at any base and has value zero. -/
theorem zero_summand (b : ℕ) (x : ℝ) : chainTest b 0 = true ∧ weighted b 0 x = 0 := by
  simp [chainTest, chainTestUpTo, chainSumUpTo, weighted]

/-- The exponents two and three are distinct chain heads at base six despite their
common factors with six. -/
theorem composite_independence :
    LinearIndependent ℚ (fun i : Fin 2 ↦ modAlgebraic
      (weighted 6 (X ^ (![2, 3] : Fin 2 → ℕ) i) (1 / 2 : ℝ))) := by
  apply linearIndependent_weighted_monomials (by decide) _ _ half_mem half_algebraic
  · intro i
    fin_cases i <;> decide
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

/-- Same-chain monomials at base six have a nonzero algebraic difference at `1/2`. -/
theorem same_chain_nonzero_difference :
    weighted 6 (X ^ 2) (1 / 2 : ℝ) - weighted 6 (X ^ 12) (1 / 2 : ℝ) = 1 / 4 := by
  have he : (X ^ 2 - X ^ 12 : ℚ[X]) = X ^ 2 - (X ^ 2).comp (X ^ 6) := by
    rw [pow_comp, X_comp, ← pow_mul]
  have ht := weighted_of_coboundary (by decide) he half_mem
  have hs₁ := hasSum_weighted (b := 6) (r := (X ^ 2 : ℚ[X])) (by decide)
    (by simp [coeff_X_pow]) (t := (1 / 2 : ℝ)) (by norm_num)
  have hs₂ := hasSum_weighted (b := 6) (r := (X ^ 12 : ℚ[X])) (by decide)
    (by simp [coeff_X_pow]) (t := (1 / 2 : ℝ)) (by norm_num)
  have hs : weighted 6 (X ^ 2 - X ^ 12) (1 / 2 : ℝ) =
      weighted 6 (X ^ 2) (1 / 2 : ℝ) - weighted 6 (X ^ 12) (1 / 2 : ℝ) := by
    simpa only [weighted, map_sub] using (hs₁.sub hs₂).tsum_eq
  rw [← hs, ht]
  norm_num

/-- The coincident columns at base six give a polynomial relation between the actual readings. -/
theorem same_chain_dependence :
    let r : Fin 2 → ℚ[X] := ![X ^ 2, X ^ 12]
    ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧
      MvPolynomial.aeval (fun i ↦ weighted 6 (r i) (1 / 2 : ℝ)) P = 0 := by
  intro r
  let w : Fin 2 → ℚ := ![1, -1]
  have hr (i : Fin 2) : (r i).coeff 0 = 0 := by
    fin_cases i <;> norm_num [r, coeff_X_pow]
  have hD (i : Fin 2) : (r i).natDegree ≤ 12 := by
    fin_cases i <;> norm_num [r]
  have hw : w ≠ 0 := by
    intro hw
    have h0 := congrFun hw (0 : Fin 2)
    norm_num [w] at h0
  apply exists_polynomial_relation_of_chainColumn (by decide) hr hD half_mem half_algebraic hw
  apply (isAlgebraic_sum_weighted_iff_chainColumn (by decide) hr hD half_mem half_algebraic w).mp
  have hh : (∑ i, (w i : ℝ) * weighted 6 (r i) (1 / 2 : ℝ)) = 1 / 4 := by
    simpa [Fin.sum_univ_two, w, r, sub_eq_add_neg] using same_chain_nonzero_difference
  rw [hh]
  simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 4 : ℚ)

/-- A nonzero telescoping polynomial can still give an exact zero at `1/2`. -/
theorem algebraic_zero_from_nonzero_summand :
    let q : ℚ[X] := X ^ 2 - C (1 / 2) * X
    let r := q - q.comp (X ^ 6)
    r ≠ 0 ∧ weighted 6 r (1 / 2 : ℝ) = 0 := by
  dsimp only
  constructor
  · intro he
    have h := congrArg (fun p : ℚ[X] ↦ p.coeff 12) he
    rw [coeff_sub, ← expand_eq_comp_X_pow, show (12 : ℕ) = 2 * 6 by decide,
      coeff_expand_mul (by decide)] at h
    norm_num [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at h
  · rw [weighted_of_coboundary (by decide) rfl half_mem]
    norm_num

/-- The open-interval restriction matters even when the finite test fails. -/
theorem zero_argument : weighted 2 (X ^ 2) (0 : ℝ) = 0 := by
  simp [weighted, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]

#print axioms chainTestUpTo_eq_chainTest
#print axioms eq_chainPrimitive_sub_comp
#print axioms isAlgebraic_weighted_iff_chainTest
#print axioms weighted_eq_zero_iff_minpoly_dvd
#print axioms isAlgebraic_sum_weighted_iff_chainColumn
#print axioms finrank_weighted_modAlgebraic
#print axioms linearIndependent_weighted_monomials
#print axioms exists_polynomial_sum_weighted_iff
#print axioms exists_polynomial_relation_of_chainColumn
#print axioms linearIndependent_chainColumn_of_algebraicIndependent
#print axioms composite_independence
#print axioms same_chain_nonzero_difference
#print axioms same_chain_dependence
#print axioms algebraic_zero_from_nonzero_summand

end MahlerChainChecks

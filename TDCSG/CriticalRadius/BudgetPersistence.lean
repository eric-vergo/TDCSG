/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudget
public import TDCSG.CriticalRadius.LineDegree
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Algebraicity and degree at a least coset budget radius

A cover witnessing the least radius for a budget is minimal in radius even with its
subgroup and representatives fixed. Persistence within that cover gives algebraicity
and a degree bound independent of the budget and of the restrictions on the subgroup.
-/

public section

open Set

namespace TDCSG.CriticalRadius

variable {n M : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ} {r : ℝ} {P : AddSubgroup ℂ → Prop}

private theorem two_lt_of_mem_cosetWalkRadii (hn : n ≠ 0) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ∈ cosetWalkRadii n A H) : 2 < n := by
  by_contra! hle
  have hmem := cosetWalkRadii_subset_infiniteRadii hn h hproper hr
  rw [infiniteRadii_eq_empty_of_mem_small_orders (by interval_cases n <;> decide)] at hmem
  exact hmem

/-- The least radius for prescribed cosets has rational degree at most twice Euler's
totient of the rotation order. -/
theorem natDegree_minpoly_le_two_mul_totient_of_isLeast_cosetWalkRadii (hn : n ≠ 0) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : IsLeast (cosetWalkRadii n A H) r) : (minpoly ℚ r).natDegree ≤ 2 * n.totient := by
  obtain ⟨hs, hdeg⟩ := isIntegral_and_natDegree_minpoly_sq_le_two_of_isLeast_cosetWalkRadii
    hn h hproper hr
  rw [← finrank_cyclotomicField_of_ne_zero hn]
  exact natDegree_minpoly_le_mul_finrank_of_sq
    (two_lt_of_mem_cosetWalkRadii hn h hproper hr.1) hs hdeg

/-- For a dense subgroup the rational degree bound improves to Euler's totient. -/
theorem natDegree_minpoly_le_totient_of_isLeast_cosetWalkRadii (hn : n ≠ 0) (h : H →+ ℤ)
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : IsLeast (cosetWalkRadii n A H) r) : (minpoly ℚ r).natDegree ≤ n.totient := by
  rw [← finrank_cyclotomicField_of_ne_zero hn]
  exact natDegree_minpoly_le_finrank_of_sq_mem_cyclotomicField
    (two_lt_of_mem_cosetWalkRadii hn h hproper hr.1)
    (sq_mem_cyclotomicField_of_isLeast_cosetWalkRadii hn h hdense hproper hr)

/-- A witness for the least budget radius also attains the least radius when that
particular cover is prescribed. -/
theorem exists_isLeast_cosetWalkRadii_of_isLeast_cosetBudgetRadii
    (hr : IsLeast (cosetBudgetRadii n M P) r) :
    ∃ (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ), A.card ≤ M ∧ P H ∧
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      IsLeast (cosetWalkRadii n A H) r := by
  obtain ⟨A, H, h, hA, hP, hproper, hw⟩ := hr.1
  exact ⟨A, H, h, hA, hP, hproper, hw, fun _ hs ↦ hr.2 ⟨A, H, h, hA, hP, hproper, hs⟩⟩

/-- The least radius for a coset budget is algebraic over the rationals. -/
theorem isAlgebraic_of_isLeast_cosetBudgetRadii (hn : n ≠ 0)
    (hr : IsLeast (cosetBudgetRadii n M P) r) : IsAlgebraic ℚ r := by
  obtain ⟨_, _, h, -, -, hproper, hw⟩ :=
    exists_isLeast_cosetWalkRadii_of_isLeast_cosetBudgetRadii hr
  exact isAlgebraic_of_isLeast_cosetWalkRadii hn h hproper hw

/-- The square of the least budget radius satisfies a monic quadratic over the rotation field. -/
theorem exists_quadratic_sq_of_isLeast_cosetBudgetRadii (hn : n ≠ 0)
    (hr : IsLeast (cosetBudgetRadii n M P) r) :
    ∃ b ∈ cyclotomicField n, ∃ c ∈ cyclotomicField n,
      ((r : ℂ) ^ 2) ^ 2 + b * (r : ℂ) ^ 2 + c = 0 := by
  obtain ⟨_, _, h, -, -, hproper, hw⟩ :=
    exists_isLeast_cosetWalkRadii_of_isLeast_cosetBudgetRadii hr
  exact exists_quadratic_sq_of_isLeast_cosetWalkRadii hn h hproper hw

/-- The square of the least budget radius is integral of degree at most two over the
rotation field. -/
theorem isIntegral_and_natDegree_minpoly_sq_le_two_of_isLeast_cosetBudgetRadii (hn : n ≠ 0)
    (hr : IsLeast (cosetBudgetRadii n M P) r) :
    IsIntegral (cyclotomicField n) ((r : ℂ) ^ 2) ∧
      (minpoly (cyclotomicField n) ((r : ℂ) ^ 2)).natDegree ≤ 2 := by
  obtain ⟨_, _, h, -, -, hproper, hw⟩ :=
    exists_isLeast_cosetWalkRadii_of_isLeast_cosetBudgetRadii hr
  exact isIntegral_and_natDegree_minpoly_sq_le_two_of_isLeast_cosetWalkRadii hn h hproper hw

/-- The rational degree of the least budget radius is bounded independently of the
number of cosets and the subgroup predicate. -/
theorem natDegree_minpoly_le_two_mul_totient_of_isLeast_cosetBudgetRadii (hn : n ≠ 0)
    (hr : IsLeast (cosetBudgetRadii n M P) r) : (minpoly ℚ r).natDegree ≤ 2 * n.totient := by
  obtain ⟨_, _, h, -, -, hproper, hw⟩ :=
    exists_isLeast_cosetWalkRadii_of_isLeast_cosetBudgetRadii hr
  exact natDegree_minpoly_le_two_mul_totient_of_isLeast_cosetWalkRadii hn h hproper hw

/-- Restricting the budget to dense subgroups puts the square of its least radius in
the rotation field. -/
theorem sq_mem_cyclotomicField_of_isLeast_cosetBudgetRadii (hn : n ≠ 0)
    (hr : IsLeast (cosetBudgetRadii n M P) r) (hdense : ∀ H, P H → Dense (H : Set ℂ)) :
    (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨_, H, h, -, hP, hproper, hw⟩ :=
    exists_isLeast_cosetWalkRadii_of_isLeast_cosetBudgetRadii hr
  exact sq_mem_cyclotomicField_of_isLeast_cosetWalkRadii hn h (hdense H hP) hproper hw

/-- For budgets restricted to dense subgroups the rational degree is at most the totient. -/
theorem natDegree_minpoly_le_totient_of_isLeast_cosetBudgetRadii (hn : n ≠ 0)
    (hr : IsLeast (cosetBudgetRadii n M P) r) (hdense : ∀ H, P H → Dense (H : Set ℂ)) :
    (minpoly ℚ r).natDegree ≤ n.totient := by
  obtain ⟨_, H, h, -, hP, hproper, hw⟩ :=
    exists_isLeast_cosetWalkRadii_of_isLeast_cosetBudgetRadii hr
  exact natDegree_minpoly_le_totient_of_isLeast_cosetWalkRadii hn h (hdense H hP) hproper hw

end TDCSG.CriticalRadius

end

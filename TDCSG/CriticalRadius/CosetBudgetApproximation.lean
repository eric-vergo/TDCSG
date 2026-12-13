/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BudgetPersistence
public import TDCSG.CriticalRadius.CosetBudgetLimit
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.FrameThreshold

/-!
# Algebraic upper bounds from coset budgets

If the critical radius is transcendental, each nonempty budget gives a strict algebraic
upper bound of uniformly bounded degree. For one fixed subgroup, every interval just
above the critical radius contains infinitely many distinct such minima. The same is
true with any restriction on the subgroup that admits this one.
-/

public section

open Filter Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n M : ℕ} {P : AddSubgroup ℂ → Prop}

/-- A nonempty budget has an attained algebraic infimum of bounded degree. -/
theorem isLeast_isAlgebraic_sInf_cosetBudgetRadii (hne : (cosetBudgetRadii n M P).Nonempty) :
    let r := sInf (cosetBudgetRadii n M P)
    IsLeast (cosetBudgetRadii n M P) r ∧ IsAlgebraic ℚ r ∧
      (minpoly ℚ r).natDegree ≤ 2 * n.totient := by
  have hn := infiniteRadii_nonempty_of_cosetBudgetRadii_nonempty hne
  have hn₀ := order_ne_zero_of_nonempty hn
  have h := isLeast_sInf_cosetBudgetRadii hn₀ hne
  exact ⟨h, isAlgebraic_of_isLeast_cosetBudgetRadii hn₀ h,
    natDegree_minpoly_le_two_mul_totient_of_isLeast_cosetBudgetRadii hn₀ h⟩

/-- A transcendental critical radius is strictly below the minimum of each nonempty
budget, independently of the subgroup restriction. -/
theorem criticalRadius_lt_sInf_cosetBudgetRadii (hr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hne : (cosetBudgetRadii n M P).Nonempty) :
    criticalRadius n < sInf (cosetBudgetRadii n M P) := by
  refine (criticalRadius_le_sInf_cosetBudgetRadii hne).lt_of_ne ?_
  intro he
  exact hr (he.symm ▸ (isLeast_isAlgebraic_sInf_cosetBudgetRadii hne).2.1)

/-- If the critical radius is transcendental, one subgroup with a proper height supplies
a sequence of attained algebraic upper bounds of uniformly bounded degree. Every interval
immediately above the critical radius contains infinitely many distinct minima. This
holds both for that subgroup alone and when any further subgroups are allowed. -/
theorem exists_cosetBudget_approximation_of_not_isAlgebraic_criticalRadius
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      ∀ P : AddSubgroup ℂ → Prop, P H →
        Tendsto (fun M ↦ sInf (cosetBudgetRadii n M P)) atTop (𝓝 (criticalRadius n)) ∧
        (∀ᶠ M in atTop, let r := sInf (cosetBudgetRadii n M P)
          IsLeast (cosetBudgetRadii n M P) r ∧ criticalRadius n < r ∧ IsAlgebraic ℚ r ∧
            (minpoly ℚ r).natDegree ≤ 2 * n.totient) ∧
        ∀ s > criticalRadius n,
          {r ∈ Ioo (criticalRadius n) s | ∃ M, IsLeast (cosetBudgetRadii n M P) r}.Infinite := by
  have hn : (infiniteRadii n).Nonempty :=
    by_contra fun he ↦ hr (isAlgebraic_criticalRadius_of_not_nonempty he)
  obtain ⟨H, h, hproper, hall⟩ := exists_fixed_subgroup_forall_gt_mem_cosetBudgetRadii hn
  refine ⟨H, h, hproper, fun P hP ↦ ?_⟩
  have hcov (r : ℝ) (hr : criticalRadius n < r) : ∃ M, r ∈ cosetBudgetRadii n M P := by
    obtain ⟨M, hM⟩ := hall r hr
    exact ⟨M, cosetBudgetRadii_mono_predicate (fun _ he ↦ he.symm ▸ hP) hM⟩
  have hlim := tendsto_sInf_cosetBudgetRadii_of_forall_gt hcov
  have hne := eventually_nonempty_cosetBudgetRadii_of_forall_gt hcov
  refine ⟨hlim, ?_, ?_⟩
  · filter_upwards [hne] with M hM
    obtain ⟨hleast, halg, hdeg⟩ := isLeast_isAlgebraic_sInf_cosetBudgetRadii hM
    exact ⟨hleast, criticalRadius_lt_sInf_cosetBudgetRadii hr hM, halg, hdeg⟩
  · intro s hs hfin
    have hmem := hfin.isClosed.mem_of_tendsto hlim (by
      filter_upwards [hne, hlim.eventually_lt_const hs] with M hM hlt
      exact ⟨⟨criticalRadius_lt_sInf_cosetBudgetRadii hr hM, hlt⟩,
        M, (isLeast_isAlgebraic_sInf_cosetBudgetRadii hM).1⟩)
    exact (lt_irrefl _) hmem.1.1

end TDCSG.CriticalRadius

end

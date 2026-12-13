/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetWalkRadii

/-!
# A bound on the number of cosets in a switch walk

The subgroup may be restricted by a predicate. Taking the predicate to be equality
with a fixed subgroup allows the representatives to vary while the subgroup stays fixed.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius

/-- Radii admitting an infinite-range switch walk covered by at most `M` cosets of
one subgroup satisfying `P` and admitting a proper integer height. -/
def cosetBudgetRadii (n M : ℕ) (P : AddSubgroup ℂ → Prop) : Set ℝ :=
  {r | ∃ (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ), A.card ≤ M ∧ P H ∧
    (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    r ∈ cosetWalkRadii n A H}

variable {n M N : ℕ} {P Q : AddSubgroup ℂ → Prop} {r s : ℝ}

/-- The empty coset cover cannot contain a walk. -/
theorem cosetBudgetRadii_zero_budget (n : ℕ) (P : AddSubgroup ℂ → Prop) :
    cosetBudgetRadii n 0 P = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro r ⟨A, _, _, hA, -, -, _, _, _, -, hcover, -⟩
  obtain ⟨b, hb, -⟩ := hcover 0
  exact (Finset.card_pos.mpr ⟨b, hb⟩).not_ge hA

/-- Increasing the number of available cosets enlarges the set of admissible radii. -/
theorem monotone_cosetBudgetRadii (n : ℕ) (P : AddSubgroup ℂ → Prop) :
    Monotone (fun M ↦ cosetBudgetRadii n M P) := by
  rintro M N hMN _ ⟨A, H, h, hA, hP, hproper, hr⟩
  exact ⟨A, H, h, hA.trans hMN, hP, hproper, hr⟩

/-- Allowing more subgroups enlarges the set of admissible radii. -/
theorem cosetBudgetRadii_mono_predicate (hPQ : ∀ H, P H → Q H) :
    cosetBudgetRadii n M P ⊆ cosetBudgetRadii n M Q := by
  rintro _ ⟨A, H, h, hA, hP, hproper, hr⟩
  exact ⟨A, H, h, hA, hPQ H hP, hproper, hr⟩

/-- A walk within the coset budget remains admissible at larger radii. -/
theorem mem_cosetBudgetRadii_of_le (hrs : r ≤ s) (hr : r ∈ cosetBudgetRadii n M P) :
    s ∈ cosetBudgetRadii n M P := by
  obtain ⟨A, H, h, hA, hP, hproper, hw⟩ := hr
  exact ⟨A, H, h, hA, hP, hproper, mem_cosetWalkRadii_of_le hrs hw⟩

/-- The admissible radii within a coset budget are bounded below. -/
theorem bddBelow_cosetBudgetRadii (n M : ℕ) (P : AddSubgroup ℂ → Prop) :
    BddBelow (cosetBudgetRadii n M P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, -, -, -, hr⟩
  exact nonneg_of_mem_cosetWalkRadii hr

/-- Once the budget admits a walk, increasing it cannot raise the infimum. -/
theorem sInf_cosetBudgetRadii_le_of_le (hMN : M ≤ N) (hne : (cosetBudgetRadii n M P).Nonempty) :
    sInf (cosetBudgetRadii n N P) ≤ sInf (cosetBudgetRadii n M P) :=
  csInf_le_csInf (bddBelow_cosetBudgetRadii ..) hne (monotone_cosetBudgetRadii n P hMN)

end TDCSG.CriticalRadius

end

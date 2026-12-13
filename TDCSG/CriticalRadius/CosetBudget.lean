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

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- Radii admitting an infinite-range switch walk covered by at most `M` cosets of
one subgroup satisfying `P` and admitting a proper integer height. -/
def cosetBudgetRadii (n M : ℕ) (P : AddSubgroup ℂ → Prop) : Set ℝ :=
  {r | ∃ (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ), A.card ≤ M ∧ P H ∧
    (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    r ∈ cosetWalkRadii n A H}

variable {n M N : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ} {P Q : AddSubgroup ℂ → Prop}
  {r s : ℝ}

/-- Translating the phase and every pulled-back centre preserves the radius of a walk. -/
theorem mem_cosetWalkRadii_of_translate {p : ℂ} {a c : ℕ → ℂ} (t : ℂ)
    (hinf : (range a).Infinite) (hcover : ∀ i, ∃ b ∈ A, a i + t - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    r ∈ cosetWalkRadii n A H := by
  refine ⟨p + t, fun i ↦ a i + t, c, ?_, ?_, hcenter, ?_, ?_⟩
  · rw [range_comp' (· + t) a]
    exact hinf.image (add_left_injective t).injOn
  · intro i
    obtain ⟨b, hb, h⟩ := hcover i
    exact ⟨b, hb, ⟨_, h⟩, (add_sub_cancel ..).symm⟩
  · simpa only [dist_add_right] using hactive
  · simpa only [add_sub_add_right_eq_sub] using hstep

/-- At order zero the difference between pulled-back and physical centre is constant. -/
theorem cosetWalkRadii_zero_order (A : Finset ℂ) (H : AddSubgroup ℂ) :
    cosetWalkRadii 0 A H = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro r ⟨p, a, c, hinf, -, hcenter, -, hstep⟩
  have heq (i : ℕ) : a i = a 0 - c 0 + c i := by
    induction i with
    | zero => rw [sub_add_cancel]
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      simp only [Nat.cast_zero, div_zero, neg_zero, exp_zero, one_pow, one_mul] at hk
      linear_combination hk + ih
  have hfin : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  refine hinf ((hfin.image (a 0 - c 0 + ·)).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hcenter i, (heq i).symm⟩

/-- A walk in prescribed cosets remains admissible at larger radii. -/
theorem mem_cosetWalkRadii_of_le (hrs : r ≤ s) (hr : r ∈ cosetWalkRadii n A H) :
    s ∈ cosetWalkRadii n A H := by
  obtain ⟨p, a, c, hinf, hcover, hcenter, hactive, hstep⟩ := hr
  exact ⟨p, a, c, hinf, hcover, hcenter, fun i ↦ (hactive i).trans hrs, hstep⟩

/-- Every radius supporting a walk in prescribed cosets is nonnegative. -/
theorem nonneg_of_mem_cosetWalkRadii (hr : r ∈ cosetWalkRadii n A H) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, -, hactive, -⟩ := hr
  exact dist_nonneg.trans (hactive 0)

/-- The admissible radii in prescribed cosets are bounded below, even when empty. -/
theorem bddBelow_cosetWalkRadii (n : ℕ) (A : Finset ℂ) (H : AddSubgroup ℂ) :
    BddBelow (cosetWalkRadii n A H) :=
  ⟨0, fun _ ↦ nonneg_of_mem_cosetWalkRadii⟩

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

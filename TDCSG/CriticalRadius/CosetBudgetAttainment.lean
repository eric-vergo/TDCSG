/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Basic
public import TDCSG.CriticalRadius.CosetBudgetPatterns
import TDCSG.CriticalRadius.CosetWalk
import TDCSG.CriticalRadius.SwitchPrefix

/-!
# Least radii under a coset budget

For fixed cosets, a limit of labelled prefixes determines a walk up to translation.
Subtracting the representative of the first label from each representative identifies
the cosets in the limit. The result for variable covers follows by finite union.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

variable {n M : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ} {P : AddSubgroup ℂ → Prop}
  {r : ℝ}

/-- In prescribed cosets, an infinite-range walk gives an injective walk with the
same radius and an explicit representative label at each step. -/
theorem exists_injective_walk_of_mem_cosetWalkRadii (hn : n ≠ 0)
    (hr : r ∈ cosetWalkRadii n A H) :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (l : ℕ → ↥A),
      Function.Injective (fun i ↦ (a i, c i)) ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, a i - (l i : ℂ) ∈ H := by
  obtain ⟨p, a, c, hinf, hcover, hcenter, hactive, hstep⟩ := hr
  obtain ⟨a', c', hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
  have hmatch (i : ℕ) : ∃ j, a' i = a j ∧ c' i = c j := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact ⟨j, Prod.mk.inj hj.symm⟩
  choose j ha hc using hmatch
  choose b hb z hz using hcover
  refine ⟨p, a', c', fun i ↦ ⟨b (j i), hb _⟩, hinj, fun i ↦ ?_, fun i ↦ ?_, hstep', fun i ↦ ?_⟩
  · rw [hc]
    exact hcenter _
  · rw [ha]
    exact hactive _
  · change a' i - b (j i) ∈ H
    rw [ha, hz, add_sub_cancel_left]
    exact (z _).2

/-- In any prescribed finite union of cosets, a walk at every slightly larger radius
gives a walk at the limiting radius. No proper height is required. -/
theorem mem_cosetWalkRadii_of_forall_gt (hn : n ≠ 0)
    (h : ∀ s > r, s ∈ cosetWalkRadii n A H) : r ∈ cosetWalkRadii n A H := by
  choose p a c l hinj hcenter hactive hstep hcover using fun m : ℕ ↦
    exists_injective_walk_of_mem_cosetWalkRadii hn
      (h (r + 1 / ((m : ℝ) + 1)) (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨q, x, y, f, hinf, hy, hq, hstep', hprefix⟩ :=
    exists_infinite_switch_walk_of_labeled_prefixes (l := l) hn (fun _ ↦ le_rfl)
      (fun m ↦ (hinj m).injOn) (fun m i _ ↦ hcenter m i) (fun m i _ ↦ hactive m i)
      (fun m i _ ↦ hstep m i)
  refine mem_cosetWalkRadii_of_translate (f 0) hinf (fun i ↦ ⟨f i, (f i).2, ?_⟩)
    hy hq hstep'
  obtain ⟨m, -, hmatch⟩ := hprefix i
  obtain ⟨hx, -, hf⟩ := hmatch i le_rfl
  obtain ⟨-, -, hf₀⟩ := hmatch 0 (Nat.zero_le i)
  rw [hx, hf, hf₀, show a m i - a m 0 + (l m 0 : ℂ) - (l m i : ℂ) =
    (a m i - (l m i : ℂ)) - (a m 0 - (l m 0 : ℂ)) by abel]
  exact H.sub_mem (hcover m i) (hcover m 0)

/-- The infimum for any prescribed finite coset cover admitting a walk is attained. -/
theorem isLeast_sInf_cosetWalkRadii (hn : n ≠ 0) (hne : (cosetWalkRadii n A H).Nonempty) :
    IsLeast (cosetWalkRadii n A H) (sInf (cosetWalkRadii n A H)) := by
  refine ⟨mem_cosetWalkRadii_of_forall_gt hn ?_, fun _ ↦ csInf_le (bddBelow_cosetWalkRadii ..)⟩
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt hne hs
  exact mem_cosetWalkRadii_of_le hts.le ht

/-- For fixed cosets the set of admissible radii is closed. -/
theorem isClosed_cosetWalkRadii (n : ℕ) (A : Finset ℂ) (H : AddSubgroup ℂ) :
    IsClosed (cosetWalkRadii n A H) := by
  by_cases hn : n = 0
  · rw [hn, cosetWalkRadii_zero_order]
    exact isClosed_empty
  rcases (cosetWalkRadii n A H).eq_empty_or_nonempty with he | hne
  · rw [he]
    exact isClosed_empty
  have h := isLeast_sInf_cosetWalkRadii hn hne
  have heq : cosetWalkRadii n A H = Ici (sInf (cosetWalkRadii n A H)) :=
    Subset.antisymm (fun _ hr ↦ h.2 hr) (fun _ hr ↦ mem_cosetWalkRadii_of_le hr h.1)
  rw [heq]
  exact isClosed_Ici

/-- A fixed budget gives a closed set of radii, even for an arbitrary restriction on
the subgroup. -/
theorem isClosed_cosetBudgetRadii (n M : ℕ) (P : AddSubgroup ℂ → Prop) :
    IsClosed (cosetBudgetRadii n M P) := by
  obtain ⟨T, hT, heq⟩ := exists_sUnion_eq_cosetBudgetRadii n M P
  rw [← heq]
  apply ((finite_cosetWalkRadii n M).subset hT).isClosed_sUnion
  intro S hS
  obtain ⟨A, H, -, rfl⟩ := hT hS
  exact isClosed_cosetWalkRadii n A H

/-- A radius supporting a walk within the budget has an infinite disk group. -/
theorem cosetBudgetRadii_subset_infiniteRadii (hn : n ≠ 0) :
    cosetBudgetRadii n M P ⊆ infiniteRadii n := by
  rintro _ ⟨A, H, h, -, -, hproper, hr⟩
  exact cosetWalkRadii_subset_infiniteRadii hn h hproper hr

/-- If any radius admits a walk within the budget, so does the infimum. -/
theorem isLeast_sInf_cosetBudgetRadii (hn : n ≠ 0) (hne : (cosetBudgetRadii n M P).Nonempty) :
    IsLeast (cosetBudgetRadii n M P) (sInf (cosetBudgetRadii n M P)) := by
  have hb := (bddBelow_infiniteRadii n).mono
    (cosetBudgetRadii_subset_infiniteRadii (M := M) (P := P) hn)
  exact ⟨(isClosed_cosetBudgetRadii n M P).csInf_mem hne hb, fun _ ↦ csInf_le hb⟩

end TDCSG.CriticalRadius

end

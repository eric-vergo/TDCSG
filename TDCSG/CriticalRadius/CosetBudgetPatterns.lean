/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudget
import TDCSG.CriticalRadius.SwitchDisplacements
import Mathlib.Data.Fintype.EquivFin

/-!
# Finitely many sets of radii at a fixed coset budget

Give each representative a distinct label. Record the pairs of labels compatible with
each possible switch displacement. A walk can be transferred to any cover with the same
record by translating the phase and all the pulled-back centres. This reduces arbitrary
restrictions on the subgroup to unions from a finite family.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius

variable {n M : ℕ} {A B : Finset ℂ} {H K : AddSubgroup ℂ}

/-- Labelled changes of coset allowed by a cover. -/
private def transitions (n : ℕ) (e : ↥A ↪ Fin M) (H : AddSubgroup ℂ) :
    Set (Fin M × Fin M × ↥(switchDisplacements n)) :=
  {t | ∃ u v : ↥A, e u = t.1 ∧ e v = t.2.1 ∧
    (t.2.2 : ℂ) - ((v : ℂ) - (u : ℂ)) ∈ H}

private theorem cosetWalkRadii_subset_of_transitions_subset (hn : n ≠ 0)
    {e : ↥A ↪ Fin M} {f : ↥B ↪ Fin M}
    (hsub : transitions n e H ⊆ transitions n f K) :
    cosetWalkRadii n A H ⊆ cosetWalkRadii n B K := by
  rintro r ⟨p, a, c, hinf, hcover, hcenter, hactive, hstep⟩
  choose b hb z hz using hcover
  let u (i : ℕ) : ↥A := ⟨b i, hb i⟩
  have hedge (i : ℕ) : ∃ v w : ↥B, f v = e (u i) ∧ f w = e (u (i + 1)) ∧
      a (i + 1) - a i - ((w : ℂ) - (v : ℂ)) ∈ K := by
    obtain ⟨_, hk⟩ := hstep i
    have hd := sub_mem_switchDisplacements_of_switch hn (hcenter i) (hcenter (i + 1)) hk
    apply hsub (a := (e (u i), e (u (i + 1)), ⟨_, hd⟩))
    refine ⟨u i, u (i + 1), rfl, rfl, ?_⟩
    change a (i + 1) - a i - (b (i + 1) - b i) ∈ H
    rw [hz (i + 1), hz i, show b (i + 1) + (z (i + 1) : ℂ) - (b i + (z i : ℂ)) -
      (b (i + 1) - b i) = (z (i + 1) : ℂ) - (z i : ℂ) by abel]
    exact H.sub_mem (z (i + 1)).2 (z i).2
  choose v w hv hw hK using hedge
  let t := (v 0 : ℂ) - a 0
  refine mem_cosetWalkRadii_of_translate t hinf (fun i ↦ ⟨v i, (v i).2, ?_⟩)
    hcenter hactive hstep
  induction i with
  | zero => simp [t]
  | succ i ih =>
    have heq : w i = v (i + 1) := f.injective ((hw i).trans (hv (i + 1)).symm)
    have h := hK i
    rw [heq] at h
    rw [show a (i + 1) + t - (v (i + 1) : ℂ) = (a i + t - (v i : ℂ)) +
      (a (i + 1) - a i - ((v (i + 1) : ℂ) - (v i : ℂ))) by abel]
    exact K.add_mem ih h

/-- At each order, covers with at most `M` representatives give just finitely many
distinct sets of radii, even over all subgroups of the complex plane. -/
theorem finite_cosetWalkRadii (n M : ℕ) :
    {S | ∃ (A : Finset ℂ) (H : AddSubgroup ℂ), A.card ≤ M ∧ S = cosetWalkRadii n A H}.Finite := by
  classical
  by_cases hn : n = 0
  · subst n
    refine (finite_singleton ∅).subset ?_
    rintro _ ⟨A, H, -, rfl⟩
    exact cosetWalkRadii_zero_order A H
  let T := {S | ∃ (A : Finset ℂ) (H : AddSubgroup ℂ), A.card ≤ M ∧ S = cosetWalkRadii n A H}
  choose A H hA heq using fun S : T ↦ S.property
  have hcard (S : T) : Fintype.card ↥(A S) ≤ Fintype.card (Fin M) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using hA S
  let e (S : T) := Classical.choice (Function.Embedding.nonempty_of_card_le (hcard S))
  refine finite_coe_iff.mp (Finite.of_injective (fun S : T ↦ transitions n (e S) (H S)) ?_)
  intro S U h
  apply Subtype.ext
  rw [heq S, heq U]
  exact Subset.antisymm (cosetWalkRadii_subset_of_transitions_subset hn h.le)
    (cosetWalkRadii_subset_of_transitions_subset hn h.ge)

/-- The budget selects a subfamily of the finite family of sets for individual covers. -/
theorem exists_sUnion_eq_cosetBudgetRadii (n M : ℕ) (P : AddSubgroup ℂ → Prop) :
    ∃ T ⊆ {S | ∃ (A : Finset ℂ) (H : AddSubgroup ℂ), A.card ≤ M ∧ S = cosetWalkRadii n A H},
      ⋃₀ T = cosetBudgetRadii n M P := by
  refine ⟨{S | ∃ (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ), A.card ≤ M ∧ P H ∧
    (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    S = cosetWalkRadii n A H}, ?_, ?_⟩
  · rintro _ ⟨A, H, _, hA, -, -, rfl⟩
    exact ⟨A, H, hA, rfl⟩
  · ext r
    constructor
    · rintro ⟨_, ⟨A, H, h, hA, hP, hproper, rfl⟩, hr⟩
      exact ⟨A, H, h, hA, hP, hproper, hr⟩
    · rintro ⟨A, H, h, hA, hP, hproper, hr⟩
      exact ⟨_, ⟨A, H, h, hA, hP, hproper, rfl⟩, hr⟩

/-- Varying the predicate on the subgroup gives only finitely many sets of radii at
fixed order and budget. -/
theorem finite_range_cosetBudgetRadii (n M : ℕ) : (range (cosetBudgetRadii n M)).Finite := by
  refine ((finite_cosetWalkRadii n M).powerset.image sUnion).subset ?_
  rintro _ ⟨P, rfl⟩
  obtain ⟨T, hT, heq⟩ := exists_sUnion_eq_cosetBudgetRadii n M P
  exact ⟨T, hT, heq⟩

end TDCSG.CriticalRadius

end

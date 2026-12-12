/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetThreshold
public import TDCSG.CriticalRadius.FoldedPotential
public import TDCSG.CriticalRadius.SevenClosePair
import TDCSG.CriticalRadius.SupercriticalCosets

/-!
# Switch walks at the supercritical order-seven candidate

The strict upper bound gives an infinite normalized walk in finitely many cosets of a
subgroup with a proper integer height. The existence result leaves subgroup density
unspecified. The strict bound also rules out signed switch balance and arbitrarily
accurate folded potentials for the unit weight.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.Seven

open CriticalRadius

private theorem infiniteRadii_seven_nonempty : (infiniteRadii 7).Nonempty :=
  ⟨candidate, infinite_GG_candidate⟩

/-- At the order-seven candidate there is an injective normalized switch walk covered by
finitely many cosets of a subgroup with a proper integer height. -/
theorem exists_infinite_switch_walk_with_finite_coset_cover_candidate :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      a 0 = c 0 ∧ Function.Injective (fun i ↦ (a i, c i)) ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ candidate) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (∀ i, c (i + 1) ≠ c i) ∧
      ∀ i, ∃ b ∈ A, a i - b ∈ H :=
  exists_infinite_switch_walk_with_finite_coset_cover_of_criticalRadius_lt
    infiniteRadii_seven_nonempty criticalRadius_lt_candidate

/-- A fixed finite coset bound works for every prefix length at the candidate radius. -/
theorem candidate_mem_boundedCosetRadii : candidate ∈ boundedCosetRadii 7 :=
  Ioi_criticalRadius_subset_boundedCosetRadii infiniteRadii_seven_nonempty
    (mem_Ioi.2 criticalRadius_lt_candidate)

/-- An injective switch walk at the order-seven candidate violates signed switch balance. -/
theorem not_signedSwitchBalance_candidate : ¬ SignedSwitchBalance 7 candidate :=
  not_signedSwitchBalance_of_criticalRadius_lt infiniteRadii_seven_nonempty
    criticalRadius_lt_candidate

/-- Some positive tolerance at the candidate admits no bounded folded potential for the unit
weight. -/
theorem exists_pos_not_hasFoldedPotential_candidate :
    ∃ ε > 0, ¬ HasFoldedPotential 7 candidate ε unitWeight := by
  by_contra! h
  exact not_signedSwitchBalance_candidate (signedSwitchBalance_of_hasFoldedPotential h)

end TDCSG.Seven

end

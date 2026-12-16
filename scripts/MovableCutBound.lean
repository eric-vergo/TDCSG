/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tensor.MovableCutBound

/-! # Downstream tests for the finite affine menu bound -/

open TDCSG TDCSG.Tensor TDCSG.Five TDCSG.Tiling.PatternSynthesis
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

namespace MovableCutBoundChecks

/-- The obstruction applies to every injective table even though the sites exist. -/
theorem seventeen (T : Fin (2 * 17) → Word 17) (hT : Function.Injective T) :
    (∃ z : Fin 17 × Site → ℂ, Function.Injective z ∧ ∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
    ¬∃ z : Fin 17 × Site → ℂ, Function.Injective z ∧
      (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧ ∀ i, Realizable z (T i) := by
  refine ⟨sites_at_iff.mpr (by decide), ?_⟩
  rintro ⟨z, hz, ho, hm⟩
  exact (by decide : ¬17 ≤ 16) (movable_bound (by decide) hz ho hT hm)

/-- The explicit mechanical table also fails at width seventeen. -/
theorem no_mechanical_seventeen :
    ¬∃ z : Fin 17 × Site → ℂ, Function.Injective z ∧
      (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧ ∀ i, Realizable z (row (m := 17) i) :=
  (seventeen (row (m := 17)) (row_injective 17)).2

/-- An existing finite placement exercises the separation result with strict witnesses. -/
theorem strict_thirteen :
    ∃ (z : Fin 13 × Site → ℂ) (θ : Fin 26 → ℝ) (b : Fin 26 → Word 13),
      Function.Injective z ∧ (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
      (∀ i, StrictCut z (θ i) 0 (row i) (b i)) ∧
      ∀ p q, p ≠ q → ∃ i, ¬(p ∈ above z (θ i) 0 ↔ q ∈ above z (θ i) 0) := by
  obtain ⟨ho, ht⟩ := menu (m := 13) (by decide) (by decide) (twice 13) (fun _ ↦ false)
  simp only [twice_walk] at ht
  have hz := ht.at_center.1
  obtain ⟨U, _, hU, _, hcut⟩ := ht
  choose θ b hθ using hcut
  refine ⟨_, θ, b, hz, ho, fun i ↦ hθ i _ hU, fun p q hpq ↦ ?_⟩
  exact exists_separating_cut_of_full_menu θ (fun _ ↦ 0) b (row_injective 13)
    (fun i ↦ (hθ i _ hU).above_eq) hpq

#print axioms exists_separating_cut_of_full_menu
#print axioms boundRayBase_ne_zero
#print axioms boundRayScale_strictMono
#print axioms boundRayScale_pos
#print axioms boundRayScale_mem
#print axioms movable_bound
#print axioms seventeen
#print axioms no_mechanical_seventeen
#print axioms strict_thirteen

end MovableCutBoundChecks

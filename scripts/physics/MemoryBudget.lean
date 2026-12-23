/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.Physics.MemoryBudget
import TDCSG.Supercritical.LargeOverlap
import Mathlib.Tactic

/-!
# Common-word caps, missing names and the uniform-target obstruction
-/

open TDCSG.Physics.SurplusMemory TDCSG.Physics.SpinWrap TDCSG.Physics.SpinMask
open TDCSG.Physics.RouteOverlap TDCSG.Supercritical
open scoped Matrix ComplexConjugate

#print axioms spellings_equal
#print axioms spellings_eight
#print axioms common_word_bound
#print axioms Pooled.joint
#print axioms Pooled.geometric
#print axioms exists_pooled
#print axioms conditional_mass
#print axioms Pooled.coherence
#print axioms uniform_target
#print axioms reading_words
#print axioms reading_bijective
#print axioms reading_recovers
#print axioms reading_bound

example : spellings 8 8 0 = 1 ∧ spellings 8 8 1 = 15 ∧ spellings 8 8 2 = 113 ∧
    spellings 5 7 2 = 59 := by decide +kernel

-- The geometric bound alone does not exclude two targets.
example : siteBound 8 (1 / 10) 2 = 529 / 25 := by
  norm_num [siteBound, show Nat.totient 8 = 4 by decide]

-- Each assignment has some common word, but no two-block cap works.
example (X : Fin 7 ↪ sites 8 8 (1 / 10) 0) (Y : Fin 7 × Bool ↪ sites 8 8 (1 / 10) 0) :
    (∃ B, Pooled 128 B X Y) ∧ ¬Pooled 128 2 X Y := by
  refine ⟨exists_pooled (admissible_of_seven_le (by decide) (by decide)) (by decide)
    (by decide) le_rfl X Y, fun h ↦ ?_⟩
  have hc := h.joint (by decide) (by decide) (by norm_num)
  exact (by decide +kernel : ¬ Fintype.card Bool ^ Fintype.card (Fin 7) ≤ spellings 8 8 2) hc

-- Two occurrences of the same name get one shared target.
example : mass (conditionalUnit false (fun _ ↦ (0 : Fin 4))
    (fun _ : Bool ↦ false) (fun _ ↦ true)) = 1 / 4 := by
  rw [conditional_mass false _ (fun _ : Bool ↦ false) (fun _ ↦ true) ⟨false, rfl⟩ (by simp)]
  norm_num

-- Encode 012, 021 and 102, and erase the first slot.
private def letters : Fin 3 → Fin 3 × (Fin 3 × Fin 3) :=
  ![(0, 1, 2), (0, 2, 1), (1, 0, 2)]

private def first : Unit ↪ Fin 3 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

example : (erasedRef (write letters)).trace = 1 ∧
    (erasedBlock (write letters) first).rank ≤ 2 ∧
    2 / 9 ≤ ∑ y, |(erasedBlock_hermitian (write letters) first).eigenvalues y - 2 / 9| := by
  have hi : Function.Injective letters := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  let T : Finset (Fin 3 × Fin 3) := {(1, 2), (2, 1)}
  have hs : ∀ e i s, s ∉ T → write letters (first e, s) i = 0 := by
    intro e i s h
    rw [write_apply, ite_eq_right]
    intro he
    have h' : (letters i).2 = s := congrArg Prod.snd he
    cases e
    fin_cases i
    · exact h (h' ▸ (by decide : (1, 2) ∈ T))
    · exact h (h' ▸ (by decide : (2, 1) ∈ T))
    · exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.fst he)
  have h := uniform_target (write letters) (write_gram letters hi) first T hs
    (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  norm_num [show T.card = 2 by decide] at h
  exact h

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ErasureCodeRecovery
import Mathlib.Data.Fin.VecNotation

/-! # The explicit four-site erasure qutrit -/

@[expose] public section

namespace TDCSG.Five

/-- Free tails for the four-site qutrit, in the order `0011`, `0101`, `0110`. -/
def erasureQutritTail : Fin 3 → Fin 2 → Bool := ![![true, true], ![false, true], ![true, false]]

theorem erasureQutrit_representatives : (fun j ↦ erasureRepresentative (erasureQutritTail j)) =
    ![![false, false, true, true], ![false, true, false, true], ![false, true, true, false]] := by
  decide

private theorem erasureQutritTail_injective : Function.Injective erasureQutritTail := by
  intro i j h
  fin_cases i <;> fin_cases j <;> revert h <;> decide

private def erasureQutritIndex (j : Fin 3) : ErasureLogical 2 :=
  ⟨erasureQutritTail j, by fin_cases j <;> decide⟩

private theorem erasureQutritIndex_injective : Function.Injective erasureQutritIndex := by
  intro i j h
  exact erasureQutritTail_injective (congrArg (fun x : ErasureLogical 2 ↦ x.1) h)

/-- The displayed four-site basis corrects a known erasure and arbitrary collective relabeling. -/
theorem erasureQutrit_correct {A B : ℂ} (hAB : A ≠ B) :
    ErasureIsometry (n := 3) (K := 3) (erasureComplementAmplitude erasureQutritTail) ∧
      ErasureConditionalKL (n := 3) (K := 3) A B
        (erasureComplementAmplitude erasureQutritTail) := by
  exact ⟨erasureComplementAmplitude_isometry (n := 2) (K := 3) erasureQutritTail_injective,
    erasureComplementAmplitude_conditionalKL (n := 2) (K := 3) (index := erasureQutritIndex)
      ⟨2, rfl⟩ hAB erasureQutritIndex_injective⟩

theorem erasureQutrit_recovers {A B : ℂ} (hAB : A ≠ B) (i : Fin 4) :
    ∃ recover : ErasureRecovery 3 3, ∀ (g : Bool → Equiv.Perm ℂ) (k l j j' : Fin 3),
      erasureRecoveredOuter (erasureComplementAmplitude erasureQutritTail) i A B g recover
        k l j j' = if k = j ∧ l = j' then 1 else 0 :=
  erasureComplementAmplitude_recovers (n := 2) (K := 3) (index := erasureQutritIndex)
    ⟨2, rfl⟩ hAB erasureQutritIndex_injective i

end TDCSG.Five

end

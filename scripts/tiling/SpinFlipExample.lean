/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tiling.SpinFlipExample
import TDCSG.Tiling.PatternSynthesisBasic

/-! # Downstream checks for the six-word qubit encoder -/

set_option warningAsError true

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinFlipExampleCheck

theorem standard_table : standardThreeSwitch = PatternSynthesis.row (m := 3) := by
  funext i j
  exact (by decide : ∀ i j, standardThreeSwitch i j = PatternSynthesis.row (m := 3) i j) i j

theorem six_distinct_rows : Function.Injective sixWordTable := by decide

theorem actual_support (w : Word 3) :
    (∃ i, sixWordCode i w ≠ 0) ↔
      ∃ a : Fin 6, (fun t ↦ PatternSynthesis.row a t ^^ (t == 1)) = w := by
  rw [sixWordCode_support]
  change (∃ a, sixWordTable a = w) ↔ _
  have h (a : Fin 6) : sixWordTable a = (fun t ↦ PatternSynthesis.row a t ^^ (t == 1)) := by
    funext t
    change (standardThreeSwitch a t ^^ (t == 1)) = (PatternSynthesis.row a t ^^ (t == 1))
    rw [standard_table]
  simp only [h]

theorem unused_words (i : Fin 2) :
    sixWordCode i ![false, false, false] = 0 ∧ sixWordCode i ![true, true, true] = 0 := by
  constructor
  · by_contra h
    exact (by decide : ![false, false, false] ∉ Set.range sixWordTable)
      ((sixWordCode_support _).mp ⟨i, h⟩)
  · by_contra h
    exact (by decide : ![true, true, true] ∉ Set.range sixWordTable)
      ((sixWordCode_support _).mp ⟨i, h⟩)

theorem three_losses :
    ∃ V : Fin 2 → Word 3 → ℂ, IsCode V ∧
      (∀ w, (∃ i, V i w ≠ 0) ↔ w ∈ Set.range sixWordTable) ∧
      ∀ t, leak V t = 1 / 6 ∧
        ∃ D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) Bool,
          bell V t D = (2 + Real.sqrt 3) / 4 :=
  exists_sixWordCode

theorem no_failure (t : Fin 3) :
    ∃ D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) Bool,
      (∀ i e, (D (WithLp.toLp 2 (branch sixWordCode {t} i e))).fst = 0) ∧
      bell sixWordCode t D = (2 + Real.sqrt 3) / 4 :=
  sixWordCode_bell_no_failure t

#print axioms sixWordCode_isCode
#print axioms sixWordCode_support
#print axioms sixWordCode_leak
#print axioms sixWordCode_bell
#print axioms exists_sixWordCode
#print axioms standard_table
#print axioms six_distinct_rows
#print axioms actual_support
#print axioms unused_words
#print axioms three_losses
#print axioms no_failure

end TDCSG.Tiling.SpinFlipExampleCheck

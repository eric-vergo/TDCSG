/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Tests with one receiver for all three lost positions -/

noncomputable section

open TDCSG.Tiling.Distance TDCSG.Tiling.SpinFlip TDCSG.Tiling.SpinReference
open TDCSG.Walls.HiddenSpin

namespace TDCSG.Walls.HiddenSpinCheck

theorem cyclic_scores :
    IsGreatest {q | Possible @Fidelity q} ((2 + Real.sqrt 3) / 4) ∧
    IsLeast {q | Possible @Gap q} ((2 - Real.sqrt 3) / 4) ∧
    IsLeast {q | Possible @Diamond q} ((2 - Real.sqrt 3) / 2) :=
  ⟨HiddenSpin.optimal_fidelity, HiddenSpin.optimal_gap, HiddenSpin.optimal_diamond⟩

/-- The same decoder works on arbitrary coherent inputs at each loss and has
the exact optimal Bell score separately at every loss. -/
theorem cyclic_joint : ∃ D : Receiver Bool, ∀ t,
    bell (cyclic encoder t) 0 D = (2 + Real.sqrt 3) / 4 ∧
    ∀ (R : Type) (X : Op (Fin 2 × R)),
      recovered (cyclic encoder t) 0 D X = recovered (cyclic encoder 0) 0 D X := by
  obtain ⟨D, h⟩ := sixWord_pauli 0
  refine ⟨D.comp undo, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [← pairState_test, recovered_eq]
    exact h.sharp
  intro R X
  rw [recovered_eq, recovered_eq]

/-- A uniform cyclic score above one half separates the two phase conventions. -/
theorem phase_test :
    (∃ D : Receiver Bool, ∀ t, 1 / 2 < bell (cyclic encoder t) 0 D) ∧
    ∀ (B : Type) [Fintype B] (D : Receiver B), ∃ t, bell (cyclic sixWordCode t) 0 D < 1 / 2 := by
  obtain ⟨D, h⟩ := cyclic_joint
  refine ⟨⟨D, fun t ↦ ?_⟩, ?_⟩
  · rw [(h t).1]
    linarith [show 0 < Real.sqrt 3 by positivity]
  intro B _ E
  by_contra! he
  have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith [original_bound E (1 / 2) he]

/-- If this decoder is used unchanged on increasing survivors, a middle loss
leaves at most the disclosed error as its Bell success probability. -/
theorem wrong_order {B : Type} [Fintype B] (D : Receiver B)
    (h : Fidelity (cyclic encoder 0) 0 D ((2 + Real.sqrt 3) / 4)) :
    bell (increasing encoder 1) 0 D ≤ (2 - Real.sqrt 3) / 4 := by
  have h₀ : increasing encoder 0 = cyclic encoder 0 := rfl
  have hb := increasing_bound D
  rw [h₀] at hb
  linarith [h.bell_bound]

/-- Sharpness of all increasing-order thresholds with the same fixed code. -/
theorem increasing_range (f g d : ℝ) :
    (∃ (B : Type) (_ : Fintype B) (D : Receiver B), ∀ t,
      Fidelity (increasing encoder t) 0 D f ∧ Gap (increasing encoder t) 0 D g ∧
      Diamond (increasing encoder t) 0 D d) ↔ f ≤ 1 / 2 ∧ 1 / 2 ≤ g ∧ 1 ≤ d := by
  constructor
  · rintro ⟨B, _, D, h⟩
    obtain ⟨t, ht⟩ := increasing_obstruction D
    exact ⟨(ht f).1 (h t).1, (ht g).2.1 (h t).2.1, (ht d).2.2 (h t).2.2⟩
  rintro ⟨hf, hg, hd⟩
  obtain ⟨D, h⟩ := increasing_attain
  refine ⟨Bool, inferInstance, D, fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · exact fun R _ x hx ↦ hf.trans ((h t).1 R x hx)
  · exact fun R _ X hX a b ha hb ↦ ((h t).2.1 R X hX a b ha hb).trans hg
  exact fun R _ X hX a b ha hb ↦ ((h t).2.2 R X hX a b ha hb).trans hd

#print axioms HiddenSpin.isCode
#print axioms HiddenSpin.support
#print axioms amplitude
#print axioms cyclic_encoder
#print axioms gram_cyclic
#print axioms recovered_eq
#print axioms HiddenSpin.attain
#print axioms cyclic_scores
#print axioms cyclic_joint
#print axioms original_optimal
#print axioms phase_test
#print axioms wrong_order
#print axioms increasing_pauli
#print axioms increasing_optimal
#print axioms increasing_range

end TDCSG.Walls.HiddenSpinCheck

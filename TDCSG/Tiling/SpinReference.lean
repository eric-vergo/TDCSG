/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinReferenceDual
public import TDCSG.Tiling.SpinReferencePauli
public import TDCSG.Tiling.SpinReferenceState

/-! # Sharp reference guarantees for the loss of one of three qubits -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinReference

/-- One site works against every decoder and environment, for all three converses. -/
theorem obstruction {V : Code} (hc : IsCode V) :
    ∃ t, ∀ (B : Type) [Fintype B] (D : Decoder (Fin 2) (Kept t) B) (q : ℝ),
      (Fidelity V t D q → q ≤ (2 + Real.sqrt 3) / 4) ∧
      (Gap V t D q → (2 - Real.sqrt 3) / 4 ≤ q) ∧
      (Diamond V t D q → (2 - Real.sqrt 3) / 2 ≤ q) := by
  obtain ⟨t, ht⟩ := worst_site hc
  refine ⟨t, fun B _ D q ↦ ⟨fun h ↦ h.bell_bound.trans (ht B D), ?_, ?_⟩⟩
  · intro h
    linarith [ht B D, h.bell_bound]
  intro h
  linarith [ht B D, h.bell_bound hc]

/-- One decoder per loss realizes all three guarantees simultaneously. -/
theorem attain (t : Fin 3) : ∃ D : Decoder (Fin 2) (Kept t) Bool,
    Fidelity sixWordCode t D ((2 + Real.sqrt 3) / 4) ∧
    Gap sixWordCode t D ((2 - Real.sqrt 3) / 4) ∧
    Diamond sixWordCode t D ((2 - Real.sqrt 3) / 2) := by
  obtain ⟨D, h⟩ := sixWord_pauli t
  exact ⟨D, h.fidelity, h.gap, h.diamond⟩

theorem optimal_fidelity :
    IsGreatest {q | Achievable @Fidelity q} ((2 + Real.sqrt 3) / 4) := by
  refine ⟨⟨sixWordCode, sixWordCode_isCode, fun t ↦ ?_⟩, ?_⟩
  · obtain ⟨D, hf, -⟩ := attain t
    exact ⟨Bool, inferInstance, D, hf⟩
  rintro q ⟨V, hc, h⟩
  obtain ⟨t, ht⟩ := obstruction hc
  obtain ⟨B, _, D, hD⟩ := h t
  exact (ht B D q).1 hD

theorem optimal_gap :
    IsLeast {q | Achievable @Gap q} ((2 - Real.sqrt 3) / 4) := by
  refine ⟨⟨sixWordCode, sixWordCode_isCode, fun t ↦ ?_⟩, ?_⟩
  · obtain ⟨D, -, hg, -⟩ := attain t
    exact ⟨Bool, inferInstance, D, hg⟩
  rintro q ⟨V, hc, h⟩
  obtain ⟨t, ht⟩ := obstruction hc
  obtain ⟨B, _, D, hD⟩ := h t
  exact (ht B D q).2.1 hD

theorem optimal_diamond :
    IsLeast {q | Achievable @Diamond q} ((2 - Real.sqrt 3) / 2) := by
  refine ⟨⟨sixWordCode, sixWordCode_isCode, fun t ↦ ?_⟩, ?_⟩
  · obtain ⟨D, -, -, hd⟩ := attain t
    exact ⟨Bool, inferInstance, D, hd⟩
  rintro q ⟨V, hc, h⟩
  obtain ⟨t, ht⟩ := obstruction hc
  obtain ⟨B, _, D, hD⟩ := h t
  exact (ht B D q).2.2 hD

/-- Even if each site meets only one of the optimal guarantees, all leaks coincide. -/
theorem rigidity {V : Code} (hc : IsCode V)
    (h : ∀ t, ∃ (B : Type) (_ : Fintype B) (D : Decoder (Fin 2) (Kept t) B),
      Fidelity V t D ((2 + Real.sqrt 3) / 4) ∨ Gap V t D ((2 - Real.sqrt 3) / 4) ∨
        Diamond V t D ((2 - Real.sqrt 3) / 2)) (t : Fin 3) : leak V t = 1 / 6 := by
  refine optimal_leak hc (fun i ↦ ?_) t
  obtain ⟨B, _, D, hD⟩ := h i
  refine ⟨B, inferInstance, D, ?_⟩
  rcases hD with hD | hD | hD
  · exact hD.bell_bound
  · exact hD.fidelity.bell_bound.trans' (by linarith)
  linarith [hD.bell_bound hc]

/-- At each loss of the six-word encoder, even the best decoder is constrained by
the Bell input. -/
theorem sixWord_bell_le (t : Fin 3) {B : Type} [Fintype B] (D : Decoder (Fin 2) (Kept t) B) :
    bell sixWordCode t D ≤ (2 + Real.sqrt 3) / 4 := by
  apply le_of_not_gt
  intro h
  exact h.ne (at_threshold sixWordCode_isCode (sixWordCode_leak t).ge D h.le).2.symm

theorem PauliError.sharp {t : Fin 3} {D : Decoder (Fin 2) (Kept t) Bool}
    (h : PauliError t D) :
    (project pairState (recovered sixWordCode t D (dyad pairState pairState)).1).re =
      (2 + Real.sqrt 3) / 4 := by
  rw [pairState_test]
  exact le_antisymm (sixWord_bell_le t D) h.fidelity.bell_bound

end TDCSG.Tiling.SpinReference

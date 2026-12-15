/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailPower
import Mathlib.Tactic

/-!
# Exact separate encoders with a strictly positive common-encoder obstruction
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {A B C I S : Type*} [DecidableEq A] [DecidableEq B]

/-- Prescribe a fixed pure state on an erased register. -/
def basisState (a : A) : Matrix A A ℂ :=
  diagonal fun x ↦ if x = a then 1 else 0

theorem basisState_posSemidef (a : A) : (basisState a).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro i
  split <;> simp

@[simp] theorem trace_basisState [Fintype A] (a : A) : (basisState a).trace = 1 := by
  simp [basisState]

@[simp] theorem norm_basisState [Fintype A] (a : A) : ‖basisState a‖ = 1 := by
  rw [basisState, l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    split <;> simp
  · simpa using norm_le_pi_norm (fun i ↦ if i = a then (1 : ℂ) else 0) a

/-- Store the complete logical input in an injection into the survivor labels. -/
def store [DecidableEq S] (a : A) (f : I ↪ S) : Matrix (A × S) I ℂ :=
  of fun x i ↦ if x = (a, f i) then 1 else 0

variable [Fintype A] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Nonempty I]

omit [Fintype I] [Nonempty I] in
theorem store_isometry (a : A) (f : I ↪ S) : (store a f)ᴴ * store a f = 1 := by
  ext i j
  simp [Matrix.mul_apply, store, apply_ite (starRingEnd ℂ), Matrix.one_apply, eq_comm]

omit [Fintype A] [Nonempty I] in
theorem store_erasedRef (a : A) (f : I ↪ S) :
    erasedRef (store a f) = decoupled (basisState a) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hx : x = a <;> by_cases hy : y = a <;>
    simp [erasedRef, Matrix.mul_apply, reshape, store, decoupled, basisState,
      diagonal_apply, Matrix.one_apply, hx, hy, apply_ite (starRingEnd ℂ), ite_mul] <;> grind

theorem store_err (a : A) (f : I ↪ S) : err (store a f) (basisState_posSemidef a) = 0 := by
  unfold err
  rw [traceNorm_of_charpoly_diagonal _ (fun _ ↦ 0) (by simp [store_erasedRef])]
  simp

omit [DecidableEq S] in
/-- When the logical register fits in the survivors there is an actual zero-error
encoder for this cut, and the separate spectral test vanishes. -/
theorem separate (a : A) (h : Fintype.card I ≤ Fintype.card S) :
    (∃ V : Matrix (A × S) I ℂ, Vᴴ * V = 1 ∧ err V (basisState_posSemidef a) = 0) ∧
    spectralTail (decoupled_posSemidef (I := I) (basisState_posSemidef a)).isHermitian
      (Fintype.card S) = 0 := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨⟨store a f, store_isometry a f, store_err a f⟩, le_antisymm ?_ ?_⟩
  · have ht := erasedRef_two_mul_spectralTail (store a f) (store_isometry a f)
      (decoupled_posSemidef (basisState_posSemidef a)) (by simp)
    have he := store_err a f
    unfold err at he
    linarith only [ht, he]
  · let e : Fin (Fintype.card (A × I)) ≃ (A × I) := Fintype.equivOfCardEq (Fintype.card_fin _)
    apply sum_nonneg
    intro i _
    simpa [Matrix.IsHermitian.eigenvalues, e] using
      (decoupled_posSemidef (I := I) (basisState_posSemidef a)).eigenvalues_nonneg (e i)

variable [Fintype B] [Fintype C]

/-- Even when both separate tests vanish, prescribing two basis states costs at least
twice the fractional shortfall in common survivor dimension. -/
theorem basis_bound {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1) (a : A) (b : B) :
    2 * (1 - (Fintype.card C : ℝ) / Fintype.card I) ≤
      err V (basisState_posSemidef a) + err (other V) (basisState_posSemidef b) := by
  simpa using operator_bound hV (basisState_posSemidef a) (basisState_posSemidef b)
    (trace_basisState a) (trace_basisState b)

end TDCSG.Physics.SurplusMemory.JointTail

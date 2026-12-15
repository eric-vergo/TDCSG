/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionSigned
import Mathlib.Tactic.FinCases

/-!
# Permuting the three table labels

Transposition of cells and the cyclic label change generate all six
colour permutations. The same enumeration indexes the local triangles.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.FixedEdge

open Fintype TorsionGraph TorsionSigned Tetrahedron.Colour DoublingTensor
open Tetrahedron (Colour State projection label)

/-- The labelled doubling graph before the colours are forgotten. -/
def original (e : Edge 2) : Colour := (edge (doubling 2) e).1

/-- Exchange row and column. -/
def swap : Equiv.Perm Colour := Equiv.swap row column

/-- The six permutations in the order 012, 102, 210, 120, 201, 021.
Here 0, 1, 2 denote row, column and difference. -/
def perm : Fin 6 → Equiv.Perm Colour
  | 0 => Equiv.refl _
  | 1 => swap
  | 2 => swap.trans turn
  | 3 => turn
  | 4 => turn.trans turn
  | 5 => (swap.trans turn).trans turn

theorem perm_complete (x y z : Colour) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    ∃ i, perm i row = x ∧ perm i column = y ∧ perm i difference = z := by
  revert x y z
  decide

theorem perm_surjective : Function.Surjective perm := by
  intro σ
  obtain ⟨i, h₁, h₂, h₃⟩ := perm_complete (σ row) (σ column) (σ difference)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  exact ⟨i, Equiv.ext fun k => by cases k <;> assumption⟩

theorem perm_bijective : Function.Bijective perm := by
  refine (Fintype.bijective_iff_surjective_and_card perm).mpr ⟨perm_surjective, ?_⟩
  rw [card_perm, card_fin]
  decide

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (d : E → V × V) (H : Type*) [Fintype H] (t : E → Colour)

section
variable (A : Type*) [AddCommGroup A]

private def transpose : Equiv.Perm (State A H) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] [DecidableEq A]

private theorem entry_swap (k : Colour) (x y : State A H) :
    projection A H (swap k) (transpose H A x) (transpose H A y) = projection A H k x y := by
  have hd (z : State A H) : label difference (transpose H A z) = -label difference z := by
    change -z.2.1 + z.1 = -(-z.1 + z.2.1)
    simp
  cases k
  · rfl
  · rfl
  change projection A H difference _ _ = _
  simp only [projection, Matrix.of_apply, hd, neg_inj]

private theorem contraction_swap :
    TorsionGraph.contraction (colour d (swap ∘ t)) (projection A H) =
    TorsionGraph.contraction (colour d t) (projection A H) := by
  unfold TorsionGraph.contraction
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => transpose H A)
  exact fun _ => Finset.prod_congr rfl fun _ _ => (entry_swap _ _ _ _ _).symm

end

private theorem coeff_swap : coeff d H (swap ∘ t) = coeff d H t := by
  rw [coeff, coeff, contraction_swap, contraction_swap]

/-- Changing the names of all three colours preserves the coefficient. -/
theorem coeff_perm (σ : Equiv.Perm Colour) : coeff d H (σ ∘ t) = coeff d H t := by
  obtain ⟨i, rfl⟩ := perm_surjective σ
  fin_cases i
  · rfl
  · exact coeff_swap d H t
  · exact (coeff_turn d H (swap ∘ t)).trans (coeff_swap d H t)
  · exact coeff_turn d H t
  · exact (coeff_turn d H (turn ∘ t)).trans (coeff_turn d H t)
  exact (coeff_turn d H (turn ∘ swap ∘ t)).trans
    ((coeff_turn d H (swap ∘ t)).trans (coeff_swap d H t))

end TDCSG.Physics.FixedEdge

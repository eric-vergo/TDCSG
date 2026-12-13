/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.OrigamiCells
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel

/-!
# One-vertex square gluings

The L and staircase have Euler characteristics -2 and -4. On 2g+1
squares a translation by g and a reflection give characteristic -2g.
-/

@[expose] public section

namespace TDCSG.Suspension.Origami

open scoped Fin.CommRing

/-- Three unit squares arranged in an L. -/
def lShape : Origami 3 where
  h := Equiv.swap 0 1
  v := Equiv.swap 0 2

/-- Five unit squares arranged as a staircase. -/
def staircase : Origami 5 where
  h := Equiv.swap 0 1 * Equiv.swap 2 3
  v := Equiv.swap 1 2 * Equiv.swap 3 4

theorem lShape_oneCycle : lShape.OneCycle := by
  have h : ∀ i : Fin 3, ∃ n : Fin 3, lShape.turn^[n.val] i = 0 := by decide
  exact ⟨0, fun i ↦ (h i).imp' Fin.val fun _ he ↦ he⟩

theorem staircase_oneCycle : staircase.OneCycle := by
  have h : ∀ i : Fin 5, ∃ n : Fin 5, staircase.turn^[n.val] i = 0 := by decide
  exact ⟨0, fun i ↦ (h i).imp' Fin.val fun _ he ↦ he⟩

theorem lShape_cells : lShape.Transitive ∧ Nat.card lShape.Vertex = 1 ∧
    Nat.card lShape.Edge = 6 ∧ lShape.euler = -2 :=
  ⟨lShape.transitive lShape_oneCycle, lShape.card_vertex lShape_oneCycle,
    lShape.card_edge, lShape.euler_eq lShape_oneCycle⟩

theorem staircase_cells : staircase.Transitive ∧ Nat.card staircase.Vertex = 1 ∧
    Nat.card staircase.Edge = 10 ∧ staircase.euler = -4 :=
  ⟨staircase.transitive staircase_oneCycle, staircase.card_vertex staircase_oneCycle,
    staircase.card_edge, staircase.euler_eq staircase_oneCycle⟩

/-- Translation and reflection of the labels modulo 2g+1. -/
def dihedral (g : ℕ) : Origami (2 * g + 1) where
  h := Equiv.addRight (Nat.cast g)
  v := Equiv.neg _

theorem dihedral_turn (g : ℕ) (i : Fin (2 * g + 1)) : (dihedral g).turn i = i - 1 := by
  have he := Fin.natCast_self (2 * g + 1)
  push_cast at he
  change -(-i + -(Nat.cast g : Fin (2 * g + 1))) + Nat.cast g = i - 1
  rw [← sub_eq_zero]
  calc
    _ = 2 * (Nat.cast g : Fin (2 * g + 1)) + 1 := by
      rw [two_mul (Nat.cast g : Fin (2 * g + 1))]; abel
    _ = 0 := he

theorem dihedral_oneCycle (g : ℕ) : (dihedral g).OneCycle := by
  refine ⟨0, fun i ↦ ⟨i.val, ?_⟩⟩
  suffices ∀ k : ℕ, (dihedral g).turn^[k] i = i - Nat.cast k by
    rw [this, Fin.cast_val_eq_self, sub_self]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dihedral_turn, ih, Nat.cast_succ, sub_add_eq_sub_sub]

theorem dihedral_cells (g : ℕ) : (dihedral g).Transitive ∧ Nat.card (dihedral g).Vertex = 1 ∧
    Nat.card (dihedral g).Edge = 2 * (2 * g + 1) ∧ (dihedral g).euler = -2 * (g : ℤ) := by
  have h := dihedral_oneCycle g
  refine ⟨(dihedral g).transitive h, (dihedral g).card_vertex h, (dihedral g).card_edge, ?_⟩
  rw [euler_eq _ h]
  omega

end TDCSG.Suspension.Origami
end

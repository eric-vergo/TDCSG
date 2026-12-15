/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionGraphCost
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Sharp cost with a single weighted detector

All colourings compare in the same direction. A single strict comparison
therefore survives averaging the projections with any positive weights.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionGraph

open Fintype Tetrahedron Tetrahedron.Colour

scoped instance : Fintype Colour where
  elems := {row, column, difference}
  complete i := by cases i <;> simp

variable {V E X : Type*} (d : E → V × V) (w : Colour → ℚ)

/-- Use the same weighted sum of the three matrices at every edge. -/
def blend (P : Colour → Matrix X X ℚ) : Matrix X X ℚ :=
  Matrix.of fun i j => ∑ k, w k * P k i j

/-- Restore the colour of each edge separately. -/
def colour (t : E → Colour) (e : E) : Colour × V × V := (t e, d e)

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- A graph contraction using only a single matrix. -/
def read [Fintype X] (Q : Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ ((card E : ℤ) - card V) * ∑ q : V → X,
    ∏ e, Q (q (d e).1) (q (d e).2)

variable [DecidableEq E]

/-- The choices of colours at distinct entries are independent. -/
theorem read_blend [Fintype X] (P : Colour → Matrix X X ℚ) :
    read d (blend w P) =
      ∑ t : E → Colour, (∏ e, w (t e)) * contraction (colour d t) P := by
  simp only [read, blend, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, mul_left_comm]
  rfl

variable (H : Type*) [Fintype H]

omit [DecidableEq E] in
/-- Even for signed coefficients, a gap requires a distinguishing colouring. -/
theorem exists_colouring (p : ℕ) [NeZero p]
    (h : read d (blend w (projection (ZMod (p ^ 2)) H)) ≠
      read d (blend w (projection (ZMod p × ZMod p) H))) :
    ∃ t : E → Colour, contraction (colour d t) (projection (ZMod (p ^ 2)) H) ≠
      contraction (colour d t) (projection (ZMod p × ZMod p) H) := by
  classical
  contrapose! h
  rw [read_blend, read_blend]
  exact Finset.sum_congr rfl fun t _ => by rw [h t]

omit [DecidableEq E] in
/-- With positive weights there is a gap exactly when some colouring has one.
The base need not be prime. -/
theorem blend_gap_iff (hw : ∀ k, 0 < w k) (p : ℕ) [NeZero p] :
    read d (blend w (projection (ZMod (p ^ 2)) H)) ≠
      read d (blend w (projection (ZMod p × ZMod p) H)) ↔
    ∃ t : E → Colour, contraction (colour d t) (projection (ZMod (p ^ 2)) H) ≠
      contraction (colour d t) (projection (ZMod p × ZMod p) H) := by
  classical
  refine ⟨exists_colouring d w H p, ?_⟩
  rw [read_blend, read_blend]
  have hw' (t : E → Colour) : 0 < ∏ e, w (t e) := Finset.prod_pos fun e _ => hw _
  rintro ⟨t, ht⟩
  apply ne_of_lt
  apply Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left
    (contraction_le (colour d u) H p) (hw' u).le)
  exact ⟨t, Finset.mem_univ _, mul_lt_mul_of_pos_left
    (lt_of_le_of_ne (contraction_le _ _ _) ht) (hw' t)⟩

variable [Nonempty H]

omit [DecidableEq E] in
/-- Even a signed linear combination still requires sixteen entries. -/
theorem blend_sixteen
    (h : read d (blend w (projection (ZMod 49) H)) ≠
      read d (blend w (projection (ZMod 7 × ZMod 7) H))) : 16 ≤ card E := by
  obtain ⟨t, ht⟩ := exists_colouring d w H 7 h
  exact sixteen (colour d t) H ht

/-- Forget all colours in the three-step doubling graph. -/
def wiring (e : DoublingTensor.Edge 2) :=
  (DoublingTensor.edge (DoublingTensor.doubling 2) e).2

/-- The same wiring distinguishes the two order-forty-nine groups for every
positive choice of weights, including the uniform average. -/
theorem blend_sharp (hw : ∀ k, 0 < w k) :
    card (DoublingTensor.Edge 2) = 16 ∧
    read wiring (blend w (projection (ZMod 49) H)) ≠
      read wiring (blend w (projection (ZMod 7 × ZMod 7) H)) := by
  refine ⟨(sharp H).1, (blend_gap_iff wiring w H hw 7).mpr ?_⟩
  refine ⟨fun e => (DoublingTensor.edge (DoublingTensor.doubling 2) e).1, ?_⟩
  change contraction (DoublingTensor.edge (DoublingTensor.doubling 2))
        (projection (ZMod 49) H) ≠
      contraction (DoublingTensor.edge (DoublingTensor.doubling 2))
        (projection (ZMod 7 × ZMod 7) H)
  rw [(sharp H).2.1, (sharp H).2.2]
  norm_num

end TDCSG.Physics.TorsionGraph

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RobustIdentity
import Mathlib.Tactic.Ring

/-!
# Rank under two errors for disjoint identity blocks

Choose a block by averaging the squared errors. Its perturbed approximation
gives a lower bound on the rank of the original approximation.
-/

@[expose] public section

open Matrix Finset

namespace TDCSG.Tensor

variable {X Y A B K : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] [Fintype K]

private theorem exists_small_block (row : A × K → X) (col : B × K → Y)
    (hr : Function.Injective row) (hc : Function.Injective col) (E : Matrix X Y ℝ)
    {d : ℝ} (he : energy E ≤ (Fintype.card A : ℝ) * Fintype.card B * d) :
    ∃ a b, energy (E.submatrix (fun i ↦ row (a, i)) (fun j ↦ col (b, j))) ≤ d := by
  let e := fun a b ↦ energy (E.submatrix (fun i ↦ row (a, i)) (fun j ↦ col (b, j)))
  have hs : ∑ a, ∑ b, e a b = energy (E.submatrix row col) := by
    simp only [e, energy, Fintype.sum_prod_type, submatrix_apply]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  by_contra! h
  have hh : ∑ _a : A, ∑ _b : B, d < ∑ a, ∑ b, e a b :=
    sum_lt_sum_of_nonempty univ_nonempty fun a _ ↦
      sum_lt_sum_of_nonempty univ_nonempty fun b _ ↦ h a b
  rw [hs] at hh
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at hh
  exact (hh.trans_le ((energy_submatrix E hr hc).trans he)).false

/-- Rank under a norm error and a divisible error, for any flattening tiled
by disjoint identity blocks after deletion of zero rows and columns. -/
theorem robust_cut [DecidableEq K] (row : A × K → X) (col : B × K → Y) (T : Matrix X Y ℝ) :
    RobustCut row col T := by
  intro hr hc hid hen Z G E b q ε hq hε hε' h hZ hG he
  rw [hen] at he
  obtain ⟨a, a', ha⟩ := exists_small_block row col hr hc E
    (d := ε ^ 2 * Fintype.card K) (he.trans_eq (by ring))
  let r := fun i ↦ row (a, i)
  let c := fun j ↦ col (a', j)
  have ht : (1 : Matrix K K ℝ) = Z.submatrix r c + G.submatrix r c + E.submatrix r c := by
    ext i j
    rw [Matrix.one_apply, ← hid a a', h]
    rfl
  exact (robust_identity hq hε hε' ht (hZ.submatrix r c) (hG.submatrix r c) ha).trans
    (Nat.cast_le.mpr (Z.rank_submatrix_le r c))

end TDCSG.Tensor

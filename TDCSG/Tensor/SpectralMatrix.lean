/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SharedRestriction
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrix restrictions and spectral operations

Every matrix is mutually obtainable with the identity of its rank by left and right
multiplication. Both constructions commute with block sums and Kronecker products.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace TDCSG.Tensor

variable {K X Y Z W : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

/-- A two-site restriction with arbitrary local linear maps. -/
def MatrixRestriction (A : Matrix X Y K) (B : Matrix Z W K) : Prop :=
  ∃ (L : Matrix Z X K) (R : Matrix Y W K), L * A * R = B

def RankProducts (K : Type*) [Field K] : Prop :=
  ∀ {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (A : Matrix X Y K) (B : Matrix Z W K),
    (A ⊗ₖ B).rank = A.rank * B.rank ∧
      (fromBlocks A 0 0 B).rank = A.rank + B.rank

omit [Fintype Z] in
theorem MatrixRestriction.rank_le {A : Matrix X Y K} {B : Matrix Z W K}
    (h : MatrixRestriction A B) : B.rank ≤ A.rank := by
  obtain ⟨L, R, rfl⟩ := h
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

open LinearMap in
theorem matrix_normalization (A : Matrix X Y K) :
    MatrixRestriction (1 : Matrix (Fin A.rank) (Fin A.rank) K) A ∧
    MatrixRestriction A (1 : Matrix (Fin A.rank) (Fin A.rank) K) := by
  classical
  let f := A.toLin'
  let e : range f ≃ₗ[K] (Fin A.rank → K) := (Module.finBasis K (range f)).equivFun
  let L := (range f).subtype ∘ₗ e.symm.toLinearMap
  let R := e.toLinearMap ∘ₗ f.rangeRestrict
  have h : L ∘ₗ R = f := by
    ext v i
    simp [L, R]
  have hA : toMatrix' L * toMatrix' R = A := by
    rw [← toMatrix'_comp, h]
    exact toMatrix'_toLin' _
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (Subtype.val_injective.comp e.symm.injective))
  obtain ⟨Q, hQ⟩ := R.exists_rightInverse_of_surjective
    (range_eq_top.mpr (e.surjective.comp (range_eq_top.mp f.range_rangeRestrict)))
  refine ⟨⟨toMatrix' L, toMatrix' R, by rw [Matrix.mul_one, hA]⟩, toMatrix' P, toMatrix' Q, ?_⟩
  conv_lhs => arg 1; arg 2; rw [← hA]
  rw [← Matrix.mul_assoc, ← toMatrix'_comp, hP, toMatrix'_id, Matrix.one_mul,
    ← toMatrix'_comp, hQ, toMatrix'_id]

variable {X' Y' Z' W' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype W']
  {A : Matrix X Y K} {B : Matrix Z W K} {C : Matrix X' Y' K} {D : Matrix Z' W' K}

omit [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] in
theorem MatrixRestriction.product (h : MatrixRestriction A B) (k : MatrixRestriction C D) :
    MatrixRestriction (A ⊗ₖ C) (B ⊗ₖ D) := by
  obtain ⟨L, R, rfl⟩ := h
  obtain ⟨P, Q, rfl⟩ := k
  exact ⟨L ⊗ₖ P, R ⊗ₖ Q, by rw [← mul_kronecker_mul, ← mul_kronecker_mul]⟩

omit [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] in
theorem MatrixRestriction.blocks (h : MatrixRestriction A B) (k : MatrixRestriction C D) :
    MatrixRestriction (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) := by
  obtain ⟨L, R, rfl⟩ := h
  obtain ⟨P, Q, rfl⟩ := k
  exact ⟨fromBlocks L 0 0 P, fromBlocks R 0 0 Q, by simp [fromBlocks_multiply]⟩

omit [Fintype X] [Fintype Z] in
theorem rank_product [Finite X] [Finite Z] (A : Matrix X Y K) (B : Matrix Z W K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  obtain ⟨a,b⟩ := matrix_normalization A
  obtain ⟨c,d⟩ := matrix_normalization B
  simpa [one_kronecker_one] using le_antisymm (a.product c).rank_le (b.product d).rank_le

omit [Fintype X] [Fintype Z] in
theorem rank_blocks [Finite X] [Finite Z] (A : Matrix X Y K) (B : Matrix Z W K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  obtain ⟨a,b⟩ := matrix_normalization A
  obtain ⟨c,d⟩ := matrix_normalization B
  simpa [fromBlocks_one] using le_antisymm (a.blocks c).rank_le (b.blocks d).rank_le

theorem rankProducts (K : Type*) [Field K] : RankProducts K :=
  fun A B ↦ ⟨rank_product A B, rank_blocks A B⟩

end TDCSG.Tensor

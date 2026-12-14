/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A row-support converse for diagonal erased effects

Small-support effects that cover the source rule out a larger exact code.
The argument also applies to pooled effects with nonconstant positive weights.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.HiddenLocation

open scoped Matrix ComplexConjugate

variable {X I E : Type*} [Fintype X] [Fintype I] [DecidableEq X]

/-- The affected rows bound the rank of an encoder's compressed effect. -/
theorem compression_rank_le (A : Matrix X I ℂ) (d : X → ℝ) :
    (Aᴴ * Matrix.diagonal (fun x ↦ (d x : ℂ)) * A).rank ≤
      (Finset.univ.filter fun x ↦ d x ≠ 0).card := by
  classical
  calc
    _ ≤ (Matrix.diagonal (fun x ↦ (d x : ℂ))).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ ≤ _ := by
      apply Matrix.rank_le_card_of_support_subset
      rw [Function.support_subset_iff']
      intro x hx
      have hd : d x = 0 := by simpa using hx
      funext y
      simp [Matrix.row, Matrix.diagonal, hd]

/-- If every row lies in the support of a sufficiently small diagonal
effect, a nonzero encoder with scalar compressions has at most that many
logical columns. -/
theorem card_le_of_support_cover [DecidableEq I] (A : Matrix X I ℂ) (hA : A ≠ 0)
    (w : E → X → ℝ) (hw : ∀ e x, 0 ≤ w e x) (B : ℕ)
    (cover : ∀ x, ∃ e, 0 < w e x ∧ (Finset.univ.filter fun y ↦ w e y ≠ 0).card ≤ B)
    (scalar : ∀ e, ∃ c : ℂ, Aᴴ * Matrix.diagonal (fun x ↦ (w e x : ℂ)) * A =
      Matrix.diagonal fun _ ↦ c) :
    Fintype.card I ≤ B := by
  classical
  by_contra! hB
  apply hA
  ext x i
  obtain ⟨e, hp, hc⟩ := cover x
  obtain ⟨c, he⟩ := scalar e
  have hz : c = 0 := by
    by_contra hne
    have hr := compression_rank_le A (w e)
    rw [he, Matrix.rank_diagonal] at hr
    simp [hne] at hr
    exact (not_le_of_gt hB) (hr.trans hc)
  have hentry : ((Aᴴ * Matrix.diagonal (fun y ↦ (w e y : ℂ))) * A) i i =
      ∑ y, conj (A y i) * (w e y : ℂ) * A y i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rfl
  have hdiag : ((Aᴴ * Matrix.diagonal (fun y ↦ (w e y : ℂ))) * A) i i = c := by
    rw [he, Matrix.diagonal_apply_eq]
  rw [hentry, hz] at hdiag
  have hre := congrArg Complex.re hdiag
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hsum : ∑ y, w e y * Complex.normSq (A y i) = 0 := by
    rw [← hre]
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_comm (conj (A y i)), mul_assoc, mul_comm (conj (A y i)) (A y i),
      Complex.mul_conj, Complex.mul_re]
    simp
  have hnonneg (y : X) : 0 ≤ w e y * Complex.normSq (A y i) :=
    mul_nonneg (hw e y) (Complex.normSq_nonneg _)
  have hx : w e x * Complex.normSq (A x i) ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ ↦ hnonneg y) (Finset.mem_univ x)
  have hnorm : Complex.normSq (A x i) = 0 := by
    exact le_antisymm (nonpos_of_mul_nonpos_right hx hp) (Complex.normSq_nonneg _)
  simpa using hnorm

end TDCSG.Physics.HiddenLocation

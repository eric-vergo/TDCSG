/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.LossCirculation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Matrix flow on the tagged loss graph

Cell compressions give edge matrices. At a vertex their sum is precisely
the original erased effect compression. Subtracting the normalized trace
turns the scalar vertex conditions into the incidence equations.
-/

@[expose] public noncomputable section

open scoped Matrix

namespace TDCSG.Physics.LossCirculation

variable {X I L R : Type*} [Fintype X] [DecidableEq X]

/-- Projection onto the rows of one joint erased cell. -/
def cellEffect (lost : X → L × R) (edge : L × R) : Matrix X X ℂ := by
  classical
  exact Matrix.diagonal fun x ↦ if lost x = edge then 1 else 0

/-- The encoder compression contributed by a single cell. -/
def cellGram (lost : X → L × R) (A : Matrix X I ℂ) (edge : L × R) : Matrix I I ℂ :=
  Aᴴ * cellEffect lost edge * A

open scoped Classical in
/-- The number of rows in a common cell bounds the rank of its matrix. -/
theorem cellGram_rank_le [Fintype I] (lost : X → L × R) (A : Matrix X I ℂ) (edge : L × R) :
    (cellGram lost A edge).rank ≤ (Finset.univ.filter (fun x ↦ lost x = edge)).card := by
  classical
  let w (x : X) : ℝ := if lost x = edge then 1 else 0
  have hw : cellEffect lost edge = Matrix.diagonal (fun x ↦ (w x : ℂ)) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases h : lost x = edge <;> simp [w, h, cellEffect]
    · simp [w, hxy, cellEffect]
  simpa [cellGram, hw, w, ite_eq_right_iff] using HiddenLocation.compression_rank_le A w

/-- Summing cell contributions on the left recovers the left route effect. -/
theorem sum_cellGram_left [Fintype R] (lost : X → L × R) (A : Matrix X I ℂ) (l : L) :
    ∑ r, cellGram lost A (l, r) = Aᴴ * erasedEffect lost (.inl l) * A := by
  classical
  unfold cellGram
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sum_apply, cellEffect, erasedEffect, Matrix.diagonal_apply_eq, Incident]
    rw [Finset.sum_eq_single (lost x).2]
    · by_cases he : (lost x).1 = l <;> simp [Prod.ext_iff, he]
    · simp +contextual [Prod.ext_iff, eq_comm]
    · simp
  · simp [cellEffect, erasedEffect, h]

/-- Summing cell contributions on the right recovers the right route effect. -/
theorem sum_cellGram_right [Fintype L] (lost : X → L × R) (A : Matrix X I ℂ) (r : R) :
    ∑ l, cellGram lost A (l, r) = Aᴴ * erasedEffect lost (.inr r) * A := by
  classical
  unfold cellGram
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sum_apply, cellEffect, erasedEffect, Matrix.diagonal_apply_eq, Incident]
    rw [Finset.sum_eq_single (lost x).1]
    · by_cases he : (lost x).2 = r <;> simp [Prod.ext_iff, he]
    · simp +contextual [Prod.ext_iff, eq_comm]
    · simp
  · simp [cellEffect, erasedEffect, h]

variable [Fintype I] [DecidableEq I]

/-- Remove the scalar trace component of a logical matrix. -/
def centered (B : Matrix I I ℂ) : Matrix I I ℂ :=
  B - (B.trace / (Fintype.card I : ℂ)) • 1

/-- At a vertex the centered cell blocks sum to zero exactly when the
uncentered sum is scalar. -/
theorem sum_centered_eq_zero_iff {J : Type*} [Fintype J] [Nonempty I]
    (B : J → Matrix I I ℂ) :
    (∑ j, centered (B j)) = 0 ↔ ∃ c : ℂ, (∑ j, B j) = c • 1 := by
  classical
  simp only [centered, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div,
    ← Matrix.trace_sum, sub_eq_zero]
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨c, hc⟩
    have hcard : (Fintype.card I : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_div_cancel_right₀ _ hcard]

end TDCSG.Physics.LossCirculation

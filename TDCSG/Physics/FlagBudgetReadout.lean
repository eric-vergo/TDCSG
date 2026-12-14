/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.FlagBudget
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Reading the success sector preserves all logical coherences

The flag is a projection on the decoder ancilla. The coefficient of a
logical matrix unit is an inner product over that sector and the lost record.
-/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace TDCSG.Physics.FlagBudget

variable {ι e a : Type*} [Fintype e] [Fintype a] [DecidableEq ι]

/-- The postselected environment amplitude at input letter i and output letter j. -/
def successVector (B : Matrix (a × ι) (e × ι) ℂ) (i j : ι) : EuclideanSpace ℂ (a × e) :=
  WithLp.toLp 2 (fun x ↦ B (x.1, j) (x.2, i))

/-- The (l,m) output entry from the (i,j) logical matrix unit, after projecting
onto the success sector and tracing out that sector and the lost record. -/
def successEntry (B : Matrix (a × ι) (e × ι) ℂ) (i j l m : ι) : ℂ :=
  ⟪successVector B j m, successVector B i l⟫_ℂ

/-- A common success amplitude gives the same success weight on every logical
matrix unit, including the off-diagonal matrix units. -/
theorem successEntry_block (C : Matrix a e ℂ) (i j l m : ι) :
    successEntry (blockDiagonal (fun _ : ι ↦ C)) i j l m =
      if l = i ∧ m = j then (gram C).trace else 0 := by
  classical
  unfold successEntry successVector
  by_cases hl : l = i <;> by_cases hm : m = j
  · subst l
    subst m
    simp only [blockDiagonal_apply, ite_true, and_self, PiLp.inner_apply,
      RCLike.inner_apply, gram, trace, diag_apply,
      Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact mul_comm _ _
  all_goals simp [hl, hm, blockDiagonal_apply, PiLp.inner_apply, Pi.zero_def]

/-- Exact heralding on every logical matrix unit characterizes the shared
success amplitude. This uses equality of the coherences as well as of the
diagonal success probabilities. -/
theorem successEntry_iff [Nonempty ι] (B : Matrix (a × ι) (e × ι) ℂ) (p : ℂ) :
    (∀ i j l m, successEntry B i j l m = if l = i ∧ m = j then p else 0) ↔
      ∃ C : Matrix a e ℂ, B = blockDiagonal (fun _ : ι ↦ C) ∧ (gram C).trace = p := by
  constructor
  · intro h
    let i₀ : ι := Classical.arbitrary ι
    let C : Matrix a e ℂ := Matrix.of fun k r ↦ B (k, i₀) (r, i₀)
    have hzero (i l : ι) (hl : l ≠ i) : successVector B i l = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simpa [successEntry, hl] using h i i l l
    have heq (i : ι) : successVector B i i = successVector B i₀ i₀ := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      have he (j k : ι) : ⟪successVector B j j, successVector B k k⟫_ℂ = p := by
        simpa [successEntry] using h k j k j
      simp only [inner_sub_left, inner_sub_right, he, sub_self]
    have hB : B = blockDiagonal (fun _ : ι ↦ C) := by
      apply Matrix.ext
      rintro ⟨k, l⟩ ⟨r, i⟩
      by_cases hl : l = i
      · subst l
        simpa [C, successVector, blockDiagonal_apply] using
          congrArg (fun x : EuclideanSpace ℂ (a × e) ↦ x.ofLp (k, r)) (heq i)
      · simpa [successVector, blockDiagonal_apply, hl] using
          congrArg (fun x : EuclideanSpace ℂ (a × e) ↦ x.ofLp (k, r)) (hzero i l hl)
    refine ⟨C, hB, ?_⟩
    have hh := h i₀ i₀ i₀ i₀
    rw [hB, successEntry_block] at hh
    simpa only [and_self, ite_true] using hh
  · rintro ⟨C, rfl, rfl⟩ i j l m
    exact successEntry_block C i j l m

variable {r : Type*} [Fintype ι]

/-- The success channel tensored with an untouched reference is a scalar
multiple of the identity entry by entry. The reference indices are arbitrary. -/
theorem success_reference (C : Matrix a e ℂ) (X : Matrix (ι × r) (ι × r) ℂ)
    (l m : ι) (x y : r) :
    (∑ i, ∑ j, successEntry (blockDiagonal (fun _ : ι ↦ C)) i j l m *
        X (i, x) (j, y)) = (gram C).trace * X (l, x) (m, y) := by
  simp only [successEntry_block, ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single l]
  · simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp


variable {v : Type*} [Fintype v] [DecidableEq v]

/-- A physical decoder with the given success probability exists exactly
when a success marginal with that trace fits the split budget. -/
theorem achievable_successEntry_iff [Nonempty ι] (V : Matrix v (e × ι) ℂ)
    (p : ℂ) (s f : ℕ) :
    (∃ U : Matrix ((Fin s × ι) ⊕ (Fin f × ι)) v ℂ, gram U = 1 ∧
      ∀ i j l m, successEntry (toRows₁ (U * V)) i j l m =
        if l = i ∧ m = j then p else 0) ↔
    ∃ S : Matrix e e ℂ, Achievable V S s f ∧ S.trace = p := by
  constructor
  · rintro ⟨U, hU, hUV⟩
    obtain ⟨C, hC, hp⟩ := (successEntry_iff _ _).mp hUV
    exact ⟨gram C, ⟨U, C, hU, rfl, hC⟩, hp⟩
  · rintro ⟨S, ⟨U, C, hU, hC, hUV⟩, hp⟩
    exact ⟨U, hU, (successEntry_iff _ _).mpr ⟨C, hUV, hC ▸ hp⟩⟩

end TDCSG.Physics.FlagBudget

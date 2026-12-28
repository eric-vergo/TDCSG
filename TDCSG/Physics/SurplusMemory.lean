/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SurplusMemorySpin
public import TDCSG.Physics.SurplusMemoryResidue
public import TDCSG.Physics.SurplusMemoryMoment
import Mathlib.Tactic

/-!
# Sparse columns in a bounded-phase alphabet

The theorems are about finite families of matrices indexed by words. That each column has at most
one compatible surviving word is a hypothesis here. It gives a diagonal survivor marginal, and the
residue count bounds its largest diagonal entry. The case behind it, one orbit column for a fixed
erased word that contains every name, is argued in `notes/proofs/physics-surplus-memory.md`.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace TDCSG.Physics.SurplusMemory

variable {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]

/-- Sparse rows on one side suffice. The trace on the right is the
retained mass, with no division by the probability of the test. -/
theorem sparse_purity (M : P → Matrix A B ℂ) {C : ℝ}
    (h : ∀ p a b b', M p a b ≠ 0 → M p a b' ≠ 0 → b = b')
    (hb : ∀ b, ∑ p, ∑ a, ‖M p a b‖ ^ 2 ≤ C) :
    mass (∑ p, (M p)ᴴ * M p) ≤ C * ∑ p, mass (M p) := by
  let D := ∑ p, (M p)ᴴ * M p
  have hd (b) : ‖D b b‖ = ∑ p, ∑ a, ‖M p a b‖ ^ 2 := by
    have he : D b b = ((∑ p, ∑ a, ‖M p a b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [D, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum,
        Complex.ofReal_pow, ← Complex.conj_mul', starRingEnd_apply]
    rw [he, Complex.norm_of_nonneg (by positivity)]
  have ho (b b') (hne : b ≠ b') : D b b' = 0 := by
    simp only [D, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    refine sum_eq_zero fun p _ ↦ sum_eq_zero fun a _ ↦ ?_
    by_cases he : M p a b = 0
    · simp [he]
    have : M p a b' = 0 := by_contra fun hc ↦ hne (h p a b b' he hc)
    rw [this, mul_zero]
  calc
    _ ≤ ∑ b, C * ‖D b b‖ := by
      refine sum_le_sum fun b _ ↦ ?_
      rw [sum_eq_single_of_mem b (mem_univ _)
        (fun j _ hj ↦ by simp [show (∑ p, (M p)ᴴ * M p) b j = 0 from ho b j hj.symm])]
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((hd b).le.trans (hb b)) (norm_nonneg _)
    _ = _ := by
      simp only [hd, ← Finset.mul_sum, mass]
      rw [sum_comm]
      exact congrArg (C * ·) (sum_congr rfl fun p _ ↦ sum_comm)

variable {α : Type*} [Fintype α] [DecidableEq α] {L e s : ℕ}

/-- Fix the complete survivor word. Its required erased residue vector bounds
the number of nonzero cells even after arbitrary additional projections. -/
theorem completion_bound (M : P → Matrix (Fin e → α) (Fin s → α) ℂ)
    (b : Fin s → α) {c : ℝ}
    (h : ∀ p a, M p a b ≠ 0 → residue a + residue b = (1 : α → ZMod L))
    (hc : ∀ a, ∑ p, ‖M p a b‖ ^ 2 ≤ c) :
    ∑ p, ∑ a, ‖M p a b‖ ^ 2 ≤ completions e ((1 : α → ZMod L) - residue b) * c := by
  rw [sum_comm, completions, ← nsmul_eq_mul, ← sum_const]
  rw [← sum_filter_of_ne (p := fun a ↦ residue a = (1 : α → ZMod L) - residue b)
    (f := fun a ↦ ∑ p, ‖M p a b‖ ^ 2) (by
      intro a _ ha
      by_contra hne
      apply ha
      refine sum_eq_zero fun p _ ↦ ?_
      have : M p a b = 0 := by_contra fun hh ↦ hne (eq_sub_of_add_eq (h p a hh))
      simp [this])]
  exact sum_le_sum fun a _ ↦ hc a

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq P]

/-- A full finite phase average for any reference and any cut, given the
one-sided row sparsity and a ceiling on residue completions. -/
theorem sector_moment (M : P → Matrix (Fin e → α) (Fin s → α) ℂ) (u : I → R → ℂ)
    (hu : ∑ i, ∑ x, ‖u i x‖ ^ 2 = 1) {c C : ℝ}
    (hs : ∀ p a b b', M p a b ≠ 0 → M p a b' ≠ 0 → b = b')
    (h : ∀ b p a, M p a b ≠ 0 → residue a + residue b = (1 : α → ZMod L))
    (hc : ∀ b a, ∑ p, ‖M p a b‖ ^ 2 ≤ c)
    (hC : ∀ b : Fin s → α, completions e ((1 : α → ZMod L) - residue b) * c ≤ C) :
    ∑ r, ∑ x, ∑ y, ‖residual (fun z ↦ coefficient M u z.1 z.2 x y) r‖ ^ 2 ≤
      (Fintype.card (P × I → ZMod 4) : ℝ) * (C * ∑ p, mass (M p)) := by
  refine (reference_moment M u).trans ?_
  rw [hu, one_pow, one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sparse_purity M hs fun b ↦ (completion_bound M b (h b) (hc b)).trans (hC b)

end TDCSG.Physics.SurplusMemory

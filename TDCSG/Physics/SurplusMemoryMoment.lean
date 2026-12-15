/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SurplusMemoryCut
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Ordered phase moments with a reference

The ordered off-diagonal pairs are orthogonal for independent fourth
roots. This is a finite moment calculation without a concentration claim.
-/

@[expose] public noncomputable section

open ZMod Finset AddChar
open scoped ComplexConjugate Matrix

namespace TDCSG.Physics.SurplusMemory

variable {J : Type*} [DecidableEq J] [Fintype J]

/-- Off-diagonal part of the quadratic expression. -/
def residual (c : J × J → ℂ) (r : J → ZMod 4) : ℂ :=
  ∑ p : J × J with p.1 ≠ p.2, stdAddChar (r p.1 - r p.2) * c p

private theorem unpaired {p q : J × J} (hp : p.1 ≠ p.2) (h : q ≠ p) :
    ∑ r : J → ZMod 4, conj (stdAddChar (r p.1 - r p.2)) *
      stdAddChar (r q.1 - r q.2) = 0 := by
  let χ : AddChar (J → ZMod 4) ℂ :=
    ⟨fun r ↦ stdAddChar (-(r p.1 - r p.2) + (r q.1 - r q.2)), by simp,
      fun r s ↦ by simp only [Pi.add_apply, ← map_add_eq_mul]; congr 1; abel⟩
  simp only [← map_neg_eq_conj, ← map_add_eq_mul]
  apply sum_eq_zero_of_ne_one (ψ := χ)
  intro he
  have hn (r : J → ZMod 4) : -(r p.1 - r p.2) + (r q.1 - r q.2) = 0 := by
    apply injective_stdAddChar
    change χ r = _
    rw [he, one_apply, map_zero_eq_one]
  by_cases h₁ : q.1 = p.1
  · have h₂ : q.2 ≠ p.2 := fun h₂ ↦ h (Prod.ext h₁ h₂)
    have := hn (fun i ↦ if i = p.2 then 1 else 0)
    simp only [h₁, ite_eq_right hp, ite_eq_right h₂, ite_true] at this
    revert this; decide
  · have := hn (fun i ↦ if i = p.1 then 1 else 0)
    by_cases h₂ : q.2 = p.1 <;>
      simp only [ite_eq_right hp.symm, ite_eq_right h₁, h₂, ite_true, ite_false] at this <;>
        revert this <;> decide

private theorem extract (p : J × J) (hp : p.1 ≠ p.2) (c : J × J → ℂ) :
    ∑ r, conj (stdAddChar (r p.1 - r p.2) * c p) * residual c r =
      (Fintype.card (J → ZMod 4) : ℂ) * ‖c p‖ ^ 2 := by
  simp only [residual, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem p (mem_filter.mpr ⟨mem_univ _, hp⟩)]
  · simp only [Complex.conj_mul', norm_mul, norm_apply, one_mul, sum_const, card_univ, nsmul_eq_mul]
  intro q _ h
  simp only [map_mul, mul_mul_mul_comm (conj (stdAddChar _)) (conj (c p)),
    ← Finset.sum_mul, unpaired hp h, zero_mul]

/-- The diagonal is constant and the reverse ordering makes no contribution. -/
theorem phase_moment (c : J × J → ℂ) :
    ∑ r, ‖residual c r‖ ^ 2 = (Fintype.card (J → ZMod 4) : ℝ) *
      ∑ p : J × J with p.1 ≠ p.2, ‖c p‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  conv_lhs =>
    arg 2; ext r
    rw [← Complex.conj_mul']
    lhs; unfold residual
  simp only [map_sum, Finset.sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun p hp ↦ extract p (mem_filter.mp hp).2 c

variable {A B P R I : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype R] [Fintype I]
  [DecidableEq P] [DecidableEq I]

/-- The expected squared deviation for full erased and reference entries is
bounded by the survivor purity times the squared input mass. No rank or
diagonality assumption is needed on the erased state. -/
theorem reference_moment (M : P → Matrix A B ℂ) (u : I → R → ℂ) :
    ∑ r, ∑ x, ∑ y, ‖residual (fun z ↦ coefficient M u z.1 z.2 x y) r‖ ^ 2 ≤
      (Fintype.card (P × I → ZMod 4) : ℝ) *
        ((∑ i, ∑ x, ‖u i x‖ ^ 2) ^ 2 * mass (∑ p, (M p)ᴴ * M p)) := by
  rw [← reference_mass]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext x
    rw [sum_comm]
    arg 2; ext y
    rw [phase_moment]
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext y
    rw [sum_comm]
  rw [sum_comm]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
  simp only [Fintype.sum_prod_type (α₁ := P × I)]
  exact le_of_eq (sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ sum_comm)

end TDCSG.Physics.SurplusMemory

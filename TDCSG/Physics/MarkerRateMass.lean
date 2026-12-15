/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateGram
import Mathlib.Tactic

/-! # Fibre weights, contraction and the formula for infidelity -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss LossCirculation ZoomDecoder
open scoped ComplexOrder

variable {X I Y Z D : Type*} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [Fintype D]
  [DecidableEq I]

omit [DecidableEq I] in
theorem sector_weight (l : X → Bool) (k : X → Y) (split : Function.Injective fun x ↦ (l x, k x))
    (A : Matrix X I ℂ) (b : Bool) :
    matrixWeight (lossBranch l k b * A) =
      ∑ x, if l x = b then ((A * Aᴴ) x x).re else 0 := by
  classical
  rw [weight_eq, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ,
    lossBranch_gram l k split, trace_mul_cycle, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : l x = b <;> simp [Matrix.mul_diagonal, h]

omit [Fintype I] in
theorem sector_contraction (l : X → Bool) (k : X → Y)
    (split : Function.Injective fun x ↦ (l x, k x))
    (A : Matrix X I ℂ) (hA : Aᴴ * A = 1) (b : Bool) :
    (1 - (lossBranch l k b * A)ᴴ * (lossBranch l k b * A)).PosSemidef := by
  classical
  have hp : (1 - (lossBranch l k b)ᴴ * lossBranch l k b).PosSemidef := by
    rw [lossBranch_gram l k split, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro x
    split <;> simp
  have hm := hp.conjTranspose_mul_mul_same A
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hA, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Aᴴ * _), ← conjTranspose_mul] at hm

theorem sector_weight_sum (l : X → Bool) (k : X → Y)
    (split : Function.Injective fun x ↦ (l x, k x)) (A : Matrix X I ℂ) (hA : Aᴴ * A = 1) :
    ∑ b, matrixWeight (lossBranch l k b * A) = Fintype.card I := by
  simp only [sector_weight l k split A]
  rw [Finset.sum_comm]
  simpa [trace, Complex.re_sum] using
    (show (A * Aᴴ).trace.re = (Fintype.card I : ℝ) by
      rw [trace_mul_comm, hA, trace_one, Complex.natCast_re])

/-- The branches for one erased label together see all the mass outside
the opposite diagonal. Each row of an isometry has weight at most one. -/
theorem seen_mass (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (split : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (A : Matrix X I ℂ) (hA : Aᴴ * A = 1) (b : Bool) :
    (Fintype.card I : ℝ) - (otherRows lost b).card ≤
      matrixWeight (lossBranch (lost false) (kept false) b * A) +
      matrixWeight (lossBranch (lost true) (kept true) b * A) := by
  classical
  let m (x : X) := ((A * Aᴴ) x x).re
  have h₀ (x : X) : 0 ≤ m x := (posSemidef_self_mul_conjTranspose A).diag_nonneg.1
  have h₁ (x : X) : m x ≤ 1 := by
    have hh : (1 - Aᴴ * A).PosSemidef := by rw [hA, sub_self]; exact PosSemidef.zero
    have h := ((adjoint_contraction hh).diag_nonneg (i := x)).1
    simpa [m] using h
  have total : ∑ x, m x = (Fintype.card I : ℝ) := by
    simp only [m, ← Complex.re_sum]
    change (A * Aᴴ).trace.re = _
    rw [trace_mul_comm, hA, trace_one, Complex.natCast_re]
  have hc : ((otherRows lost b).card : ℝ) =
      ∑ x, if lost false x ≠ b ∧ lost true x ≠ b then (1 : ℝ) else 0 := by
    simp [otherRows]
  rw [sector_weight _ _ (split false), sector_weight _ _ (split true), ← total, hc,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  change m x - _ ≤ (if lost false x = b then m x else 0) + (if lost true x = b then m x else 0)
  by_cases hf : lost false x = b <;> by_cases ht : lost true x = b <;>
    simp [hf, ht, h₀, h₁]

variable [DecidableEq Z] [DecidableEq Y] [Nonempty I]
  (d : D → Matrix I (Z × Y) ℂ) (hd : ∑ i, (d i)ᴴ * d i = 1)
  (lost : Bool → X → Bool) (kept : Bool → X → Y)
  (split : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
  (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
  (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)
  (A : Matrix X I ℂ) (hA : Aᴴ * A = 1)

include hd split ha hv hA in
/-- Squared distances from scalar matrices add to dimension times infidelity. -/
theorem infidelity_eq :
    (Fintype.card I : ℝ) * infidelity lost kept a v A d =
      ∑ r, ‖a r‖ ^ 2 * ∑ b, defect (blocks d (v r) (lossBranch (lost r) (kept r) b * A)) := by
  have hk : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (r : Bool) (B : Matrix Y I ℂ) :
      matrixWeight (stack (blocks d (v r) B)) = matrixWeight B := by
    rw [weight_eq, blocks_gram d hd, hv, one_smul, ← weight_eq]
  have hw : ∑ r, ‖a r‖ ^ 2 = 1 := by rw [Fintype.sum_bool, prob_sum a ha]
  simp only [defect_eq, he, Finset.sum_sub_distrib, sector_weight_sum _ _ (split _) A hA,
    mul_sub, ← Finset.sum_mul, hw, one_mul, ← Finset.sum_div, ← mul_div_assoc]
  unfold infidelity
  field_simp

end TDCSG.Physics.MarkerRate

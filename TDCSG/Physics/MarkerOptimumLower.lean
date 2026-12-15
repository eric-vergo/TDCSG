/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerOptimumTraces
import Mathlib.Tactic

/-! # A two-sector bound from three estimates on the decoder traces -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate LossCirculation

variable {D Z I X Y : Type*} [Fintype D] [Fintype Z] [Fintype I] [Fintype X]
  [Fintype Y] [DecidableEq Y]

/-- Decoder converse for any two erased sectors with a sign change in the second.
The three hypotheses on norms can be checked directly on a joint decoder. -/
theorem joint_lower_of_traces (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1)
    (A : Matrix X I ℂ) (d : D → Matrix I (Z × Y) ℂ)
    (W T : EuclideanSpace ℂ Z →ₗ[ℂ] EuclideanSpace ℂ D) {l m n : ℝ}
    (h₀ : ∀ r x, ‖traces d (lossBranch (lost r) (kept r) false * A) x‖ ≤ l * ‖x‖)
    (h₁ : ∀ r x, traces d (lossBranch (lost r) (kept r) true * A) x =
      if r then W x - T x else W x + T x)
    (hw : ∀ x, ‖W x‖ ≤ m * ‖x‖) (ht : ∀ x, ‖T x‖ ≤ n * ‖x‖) :
    1 - (l ^ 2 + m ^ 2 + n ^ 2 + 2 * m * n * bias a z) / (Fintype.card I : ℝ) ^ 2 ≤
      infidelity lost kept a z A d := by
  obtain ⟨s, hs, hx, hy, _, he⟩ := aligned a ha z hz
  let f (r : Bool) : EuclideanSpace ℂ Z := s r • WithLp.toLp 2 (z r)
  have hsum : ‖f false‖ ^ 2 + ‖f true‖ ^ 2 = 1 := by
    rw [hx, hy, add_comm, prob_sum a ha]
  have hsecond := signed_score W T hw ht (f false) (f true)
  rw [hsum, he] at hsecond
  have hfirst := add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h₀ false (f false)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (h₀ true (f true)) 2)
  rw [mul_pow, mul_pow, ← mul_add, hsum, mul_one] at hfirst
  have h (r e : Bool) : ‖a r‖ ^ 2 *
      (∑ i, ‖(blocks d (z r) (lossBranch (lost r) (kept r) e * A) i).trace‖ ^ 2) =
      ‖traces d (lossBranch (lost r) (kept r) e * A) (f r)‖ ^ 2 := by
    unfold f
    rw [map_smul, norm_smul, mul_pow, hs, traces_sq]
  unfold infidelity
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [Fintype.sum_bool, mul_add, h, h₁, Bool.false_eq_true, ite_true, ite_false]
  linarith only [hsecond, hfirst]

end TDCSG.Physics.MarkerOptimum

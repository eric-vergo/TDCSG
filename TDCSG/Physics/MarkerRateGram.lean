/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateBasic
public import TDCSG.Physics.MarkerRateContraction
import Mathlib.Tactic

/-! # From signed rank to a quantitative obstruction with arbitrary joint decoding -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss LossCirculation ZoomDecoder
open scoped ComplexOrder

variable {I D Z Y : Type*} [Fintype I] [Fintype D] [Fintype Z] [Fintype Y]
  [DecidableEq Y] [DecidableEq Z]

omit [DecidableEq Z] in
theorem overlap_sq_le (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    overlap v ^ 2 ≤ 1 := by
  have hu (r : Bool) : ∑ z, ‖v r z‖ ^ 2 = 1 := by
    simpa only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum,
      Complex.ofReal_re, Complex.one_re] using congrArg Complex.re (hv r)
  calc
    _ ≤ (∑ z, ‖v false z‖ * ‖v true z‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul, Complex.norm_conj] using
        norm_sum_le Finset.univ (fun z ↦ conj (v false z) * v true z)
    _ ≤ (∑ z, ‖v false z‖ ^ 2) * (∑ z, ‖v true z‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = 1 := by rw [hu, hu, one_mul]

omit [DecidableEq Z] in
theorem overlap_le (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (r s : Bool) : overlap v ^ 2 ≤ ‖∑ z, conj (v r z) * v s z‖ ^ 2 := by
  by_cases he : r = s
  · subst s
    rw [hv, norm_one, one_pow]
    exact overlap_sq_le v hv
  cases r <;> cases s
  · contradiction
  · exact le_rfl
  · have h : ∑ z, conj (v true z) * v false z =
        conj (∑ z, conj (v false z) * v true z) := by simp [mul_comm]
    rw [h, Complex.norm_conj]
    exact le_rfl
  · contradiction

variable (d : D → Matrix I (Z × Y) ℂ) (hd : ∑ i, (d i)ᴴ * d i = 1)

include hd in
/-- Summing every decoder output preserves the mixed Gram of the tagged inputs. -/
theorem blocks_gram (u v : Z → ℂ) (B C : Matrix Y I ℂ) :
    (stack (blocks d u B))ᴴ * stack (blocks d v C) =
      (∑ z, conj (u z) * v z) • (Bᴴ * C) := by
  rw [stack_gram]
  calc
    _ = Bᴴ * (tag Y u)ᴴ * (∑ i, (d i)ᴴ * d i) * tag Y v * C := by
      simp only [blocks, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hd, Matrix.mul_one, Matrix.mul_assoc Bᴴ, tag_gram, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]

variable [DecidableEq I] [Nonempty I]
  (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)

include hd hv in
theorem mixed_bound (B : Bool → Matrix Y I ℂ) (hB : ∀ r, (1 - (B r)ᴴ * B r).PosSemidef)
    (r s : Bool) :
    overlap v ^ 2 * matrixWeight (center ((B r)ᴴ * B s)) ≤
      2 * (defect (blocks d (v r) (B r)) + defect (blocks d (v s) (B s))) := by
  have hc (t : Bool) :
      (1 - (stack (blocks d (v t) (B t)))ᴴ * stack (blocks d (v t) (B t))).PosSemidef := by
    rw [blocks_gram d hd, hv, one_smul]
    exact hB t
  have h := centered_gram_le _ _ (hc r) (hc s)
  rw [blocks_gram d hd, center_smul, weight_smul] at h
  exact (mul_le_mul_of_nonneg_right (overlap_le v hv r s) (weight_nonneg _)).trans h

include hd hv in
/-- For two unweighted branches of deficient signed ranks, their combined
weight controls the sum of their decoded defects at any marker overlap. -/
theorem signed_bound (B : Bool → Matrix Y I ℂ) (hB : ∀ r, (1 - (B r)ᴴ * B r).PosSemidef)
    (hp : (B false + B true).rank < Fintype.card I)
    (hm : (B false - B true).rank < Fintype.card I) :
    overlap v ^ 2 * (matrixWeight (B false) + matrixWeight (B true)) ^ 2 ≤
      16 * (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) *
        (defect (blocks d (v false) (B false)) + defect (blocks d (v true) (B true))) := by
  have h := mixed_bound d hd v hv B hB
  have hu := add_le_add (add_le_add (add_le_add (h false false) (h true true))
    (h false true)) (h true false)
  rw [← mul_add, ← mul_add, ← mul_add] at hu
  have hk : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hn := mul_nonneg (show 0 ≤ (Fintype.card I : ℝ) by positivity) (sub_nonneg.mpr hk)
  have ht := mul_le_mul_of_nonneg_left hu hn
  have hr := mul_le_mul_of_nonneg_left (signed_obstruction _ _ hp hm) (sq_nonneg (overlap v))
  linarith only [hr, ht]

end TDCSG.Physics.MarkerRate

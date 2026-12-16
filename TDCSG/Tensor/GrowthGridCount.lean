/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # A quadratic supply of primitive directions in the positive integer square -/

@[expose] public section

open Finset

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthGrid

/-- Positive integer pairs with both coordinates bounded by the side length. -/
def box (N : ℕ) := Icc 1 N ×ˢ Icc 1 N

/-- Each primitive pair determines a different ray in any plane basis. -/
def primitivePairs (N : ℕ) :=
  (box N).filter fun p ↦ Nat.Coprime p.1 p.2

private theorem card_box (N : ℕ) : (box N).card = N ^ 2 := by
  simp [box, card_product, Nat.card_Icc, sq]

private def multiples (N d : ℕ) : Finset (ℕ × ℕ) :=
  (box (N / d)).image fun p ↦ (p.1 * d, p.2 * d)

private theorem cover (N : ℕ) :
    box N ⊆ primitivePairs N ∪ (Icc 2 N).biUnion (multiples N) := by
  intro p hp
  by_cases h : Nat.Coprime p.1 p.2
  · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  obtain ⟨ha, ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb, hb'⟩ := mem_Icc.mp hb
  let d := Nat.gcd p.1 p.2
  have hd : 2 ≤ d := by
    have hp : 0 < d := Nat.gcd_pos_of_pos_left _ ha
    change d ≠ 1 at h
    omega
  refine mem_union_right _ (mem_biUnion.mpr ⟨d, mem_Icc.mpr
    ⟨hd, (Nat.gcd_le_left _ ha).trans ha'⟩, ?_⟩)
  refine mem_image.mpr ⟨(p.1 / d, p.2 / d), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left _ ha) (by omega),
      Nat.div_le_div_right ha'⟩
  · exact mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_right _ hb) (by omega),
      Nat.div_le_div_right hb'⟩
  · exact Prod.ext (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
      (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))

private theorem reciprocal (D : ℕ) (hD : 2 ≤ D) :
    ∑ d ∈ Icc 2 D, (1 / (d : ℝ) ^ 2) ≤ 3 / 4 - 1 / (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hp : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    push_cast
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith

private theorem cost (N : ℕ) :
    4 * (∑ d ∈ Icc 2 N, (multiples N d).card) ≤ 3 * N ^ 2 := by
  by_cases hN : 2 ≤ N
  · have hs : ∑ d ∈ Icc 2 N, ((multiples N d).card : ℝ) ≤
        (N : ℝ) ^ 2 * (3 / 4) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        ((reciprocal N hN).trans (sub_le_self _ (by positivity))) (sq_nonneg _))
      rw [mul_sum]
      refine sum_le_sum fun d hd ↦ ?_
      have hd' := (mem_Icc.mp hd).1
      have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hl : ((N / d : ℕ) : ℝ) ≤ N / (d : ℝ) := by
        rw [le_div_iff₀ hp]
        exact_mod_cast Nat.div_mul_le_self N d
      have hc : (multiples N d).card ≤ (N / d) ^ 2 :=
        card_image_le.trans_eq (card_box _)
      have hc' : ((multiples N d).card : ℝ) ≤ ((N / d : ℕ) : ℝ) ^ 2 := by exact_mod_cast hc
      rw [← mul_div_assoc, mul_one, ← div_pow]
      exact hc'.trans (by gcongr)
    have ht : 4 * (∑ d ∈ Icc 2 N, ((multiples N d).card : ℝ)) ≤ 3 * (N : ℝ) ^ 2 := by
      linarith
    exact_mod_cast ht
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hN)]

/-- Charging all common divisors still leaves at least one quarter of the square. -/
theorem primitive_count (N : ℕ) : N ^ 2 ≤ 4 * (primitivePairs N).card := by
  have h := (card_le_card (cover N)).trans (card_union_le _ _)
  rw [card_box] at h
  have hu := card_biUnion_le (s := Icc 2 N) (t := multiples N)
  have hc := cost N
  omega

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthGrid

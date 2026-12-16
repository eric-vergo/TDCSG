/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformWeight
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Transferring weighted estimates through repeated addresses
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {P Q : Poly} {W d : ℝ} {r : ℕ} {p q : ℂ}
  {f : ℂ → ℂ} {M ε : ℝ}

theorem mass (hw : 1 ≤ W) (hp : Inside P r) :
    (∑ i ∈ P.coeff.support, ‖P.coeff i‖) ^ 2 ≤
      energy d W P * ((2 * (r : ℝ) + 1) * (8 * W)) := by
  have h : ∑ j ∈ P.coeff.support, 1 / weight W (height d j) ≤
      (2 * (r : ℝ) + 1) * (8 * W) := by
    refine (sum_le_sum_of_subset_of_nonneg hp (fun j _ _ ↦
      div_nonneg zero_le_one (weight_pos _ _).le)).trans ?_
    rw [box, sum_product]
    refine (sum_le_sum (fun (i : ℤ) _ ↦ reciprocal hw r (d * i))).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_interval]
    push_cast
    rfl
  simpa only [mul_one, ← sum_mul_sum, sq] using weighted_sum (d := d) (W := W) (P := P)
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) (fun _ ↦ by simpa using h)

private theorem row_bound (hw : 1 ≤ W) (hp : Inside P r) (hn : p ≠ 0)
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) (x : ℂ) :
    ∑ i ∈ P.coeff.support, 1 / weight W (height 0 i) * ‖f (x + address p q i)‖ ≤
      8 * W * M := by
  classical
  let I := Icc (-(r : ℤ)) r
  have h (j : ℤ) : ∑ i ∈ I, ‖f (x + address p q (i, j))‖ ≤ M := by
    let a := fun i ↦ x + address p q (i, j)
    have ha : Function.Injective a := by
      intro i k hik
      simp only [a, address, zsmul_eq_mul, add_right_inj, add_left_inj] at hik
      exact Int.cast_injective (mul_right_cancel₀ hn hik)
    have ht := hf.norm.sum_le_tsum (I.image a) (fun _ _ ↦ norm_nonneg _)
    rw [sum_image ha.injOn] at ht
    exact ht.trans hm
  refine (sum_le_sum_of_subset_of_nonneg hp (fun j _ _ ↦ mul_nonneg
    (div_nonneg zero_le_one (weight_pos _ _).le) (norm_nonneg _))).trans ?_
  rw [box, sum_product_right]
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reciprocal hw r 0) hM)
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  simp only [height, zero_mul, sub_zero, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h j) (div_nonneg zero_le_one (weight_pos _ _).le)

/-- A squared filter transfers to any pair of shifts once the first is nonzero. -/
theorem square_act (hw : 1 ≤ W) (hp : Inside P r) (hn : p ≠ 0)
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) (x : ℂ) :
    ‖act p q (P ^ 2) f x‖ ≤ energy 0 W P * (8 * W * M) := by
  let F := fun i j ↦ ‖f (x + address p q i + address p q j)‖
  have h := weighted_sum (P := P) (W := W) (d := 0) F (fun _ _ ↦ norm_nonneg _)
    (fun i j ↦ by unfold F; rw [add_right_comm]) (fun i ↦
      row_bound (q := q) hw hp hn hf hm (x + address p q i))
  rw [sq, act_mul]
  unfold act Finsupp.sum
  refine (norm_sum_le _ _).trans (le_trans ?_ h)
  refine sum_le_sum fun i _ ↦ ?_
  simp only [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, ← mul_assoc]

theorem error {C : ℝ} (hc : 0 < C) (he : ∀ z, ‖act p q P f z‖ ≤ ε)
    (hq : ∀ k : ℕ, ∑ i ∈ (inverseStep P Q k).coeff.support, ‖(inverseStep P Q k).coeff i‖ ≤
      C * ((2 ^ k : ℕ) : ℝ)) (x : ℂ) (k : ℕ) :
    ‖f x - act p q (half P Q k ^ 2) f x‖ ≤ C * ((2 ^ k : ℕ) : ℝ) * ε := by
  have hε := (norm_nonneg _).trans (he x)
  induction k with
  | zero =>
    simp only [half, low, one_pow, act_one, sub_self, norm_zero]
    positivity
  | succ k ih =>
    have hr : ‖act p q (inverseStep P Q k) (act p q P f) x‖ ≤
        C * ((2 ^ k : ℕ) : ℝ) * ε := by
      unfold act
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hq k) hε))
      rw [sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)
    rw [← act_mul, ← TriangleUniform.step, act_sub] at hr
    apply (norm_sub_le_norm_sub_add_norm_sub _ (act p q (half P Q k ^ 2) f x) _).trans
    refine (add_le_add ih hr).trans_eq ?_
    rw [pow_succ (2 : ℕ) k, Nat.cast_mul, Nat.cast_ofNat]
    ring
end

end TDCSG.Walls.TriangleUniform

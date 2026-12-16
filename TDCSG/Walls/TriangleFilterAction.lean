/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterEstimates
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Transferring finite lattice estimates to translated signals
-/

@[expose] public section

namespace TDCSG.Walls.TriangleFilter

open Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

def address (p q : ℂ) (i : Index) := i.1 • p + i.2 • q

def act (p q : ℂ) (P : Poly) (f : ℂ → ℂ) (x : ℂ) :=
  P.coeff.sum fun i z ↦ z * f (x + address p q i)

variable {p q : ℂ} {P Q : Poly} {f : ℂ → ℂ} {K M ε : ℝ}

@[simp] theorem act_single (i : Index) (z x : ℂ) :
    act p q (single i z) f x = z * f (x + address p q i) := by
  rw [act, coeff_single, Finsupp.sum_single_index (by simp)]

@[simp] theorem act_zero (x : ℂ) : act p q 0 f x = 0 := by simp [act]

@[simp] theorem act_one (x : ℂ) : act p q 1 f x = f x := by
  rw [one_def, act_single]
  simp [address]

theorem act_add (x : ℂ) : act p q (P + Q) f x = act p q P f x + act p q Q f x := by
  unfold act
  rw [coeff_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]

theorem act_sub (x : ℂ) : act p q (P - Q) f x = act p q P f x - act p q Q f x := by
  unfold act
  rw [coeff_sub, Finsupp.sum_sub_index (by simp [sub_mul])]

theorem act_mul (x : ℂ) : act p q (P * Q) f x = act p q P (act p q Q f) x := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [add_mul, act_add, ih₁, ih₂, act_add]
  | single i z =>
    rw [act_single]
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [mul_add, act_add, ih₁, ih₂, act_add, mul_add]
    | single j w =>
      rw [single_mul_single, act_single, act_single, mul_assoc]
      simp only [address, Prod.fst_add, Prod.snd_add, add_smul]
      congr 2
      abel_nf

theorem Decay.error (h : Decay P Q K) (he : ∀ z, ‖act p q P f z‖ ≤ ε)
    (x : ℂ) (k : ℕ) :
    ‖f x - act p q (remainder P Q k) f x‖ ≤ 17 * (K + 1) * ((2 ^ k : ℕ) : ℝ) * ε := by
  have hε := (norm_nonneg _).trans (he x)
  have hk := h.pos
  induction k with
  | zero =>
    simp only [remainder, low, one_pow, act_one, sub_self, norm_zero]
    positivity
  | succ k ih =>
    let R := increment P Q k
    have hr : ‖act p q R (act p q P f) x‖ ≤ 17 * (K + 1) * ((2 ^ k : ℕ) : ℝ) * ε := by
      unfold act
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.mass k) hε)
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)
    rw [← act_mul, show R = increment P Q k from rfl, ← step, act_sub] at hr
    apply (norm_sub_le_norm_sub_add_norm_sub _ (act p q (remainder P Q k) f x) _).trans
    refine (add_le_add ih hr).trans_eq ?_
    rw [pow_succ (2 : ℕ) k, Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem sum_inj {α : Type} (s : Finset α) (a : α → ℂ) (ha : Function.Injective a)
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) :
    ∑ i ∈ s, ‖f (a i)‖ ≤ M := by
  classical
  have ht := hf.norm.sum_le_tsum (s.image a) (fun _ _ ↦ norm_nonneg _)
  rw [sum_image ha.injOn] at ht
  exact ht.trans hm

/-- It suffices that one direction is nonzero. Each line in that direction
sees at most the total mass. -/
theorem sum_lines (hp : p ≠ 0 ∨ q ≠ 0) (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M)
    (x : ℂ) (r : ℕ) :
    ∑ i ∈ box r, ‖f (x + address p q i)‖ ≤ (2 * (r : ℝ) + 1) * M := by
  let I := Icc (-(r : ℤ)) r
  have h : ∑ _ ∈ I, M = (2 * (r : ℝ) + 1) * M := by
    rw [sum_const, nsmul_eq_mul, show I.card = 2 * r + 1 from card_interval r]
    push_cast
    rfl
  rw [← h, box]
  rcases hp with hp | hq
  · rw [sum_product_right]
    refine sum_le_sum fun j _ ↦ sum_inj I (fun i ↦ x + address p q (i,j)) ?_ hf hm
    intro i k hik
    simp only [address, zsmul_eq_mul, add_right_inj, add_left_inj] at hik
    exact Int.cast_injective (mul_right_cancel₀ hp hik)
  · rw [sum_product]
    refine sum_le_sum fun i _ ↦ sum_inj I (fun j ↦ x + address p q (i,j)) ?_ hf hm
    intro j k hjk
    simp only [address, zsmul_eq_mul, add_right_inj] at hjk
    exact Int.cast_injective (mul_right_cancel₀ hq hjk)

theorem Decay.estimate (h : Decay P Q K) (he : ∀ z, ‖act p q P f z‖ ≤ ε)
    (x : ℂ) (k : ℕ) {D : ℝ} (hd : 0 ≤ D)
    (hm : ∑ i ∈ box (4 * 2 ^ k), ‖f (x + address p q i)‖ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * (9 * D)) :
    ‖f x‖ ≤ 17 * (K + 1) * (D + (2 : ℝ) ^ k * ε) := by
  let R := remainder P Q k
  have hk := h.pos
  have hv : ‖act p q R f x‖ ≤ 17 * (K + 1) * D := by
    unfold act
    apply (norm_sum_le _ _).trans
    have hs := (sum_le_sum_of_subset_of_nonneg (remainder_inside h.left h.right k)
      (f := fun i ↦ ‖f (x + address p q i)‖) (fun _ _ _ ↦ norm_nonneg _)).trans hm
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
      (show 0 ≤ K / ((2 ^ k : ℕ) : ℝ) ^ 2 by positivity)).trans ?_)
    · rw [mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h.coeff k hi) (norm_nonneg _)
    · rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      nlinarith
  have ht := h.error he x k
  push_cast at ht
  refine (norm_le_norm_sub_add (f x) (act p q R f x)).trans ((add_le_add ht hv).trans_eq ?_)
  ring

theorem Decay.lines (h : Decay P Q K) (hp : p ≠ 0 ∨ q ≠ 0)
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) (he : ∀ z, ‖act p q P f z‖ ≤ ε)
    (x : ℂ) (k : ℕ) :
    ‖f x‖ ≤ 17 * (K + 1) * (M / ((2 : ℝ) ^ k) ^ 1 + (2 : ℝ) ^ k * ε) := by
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  apply h.estimate he x k (by positivity)
  apply (sum_lines hp hf hm _ _).trans
  push_cast
  have hn : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [pow_one, show ((2 : ℝ) ^ k) ^ 2 * (9 * (M / (2 : ℝ) ^ k)) = 9 * 2 ^ k * M by field_simp]
  exact mul_le_mul_of_nonneg_right (by linarith) hM

theorem Decay.independent (h : Decay P Q K) (hp : Function.Injective (address p q))
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) (he : ∀ z, ‖act p q P f z‖ ≤ ε)
    (x : ℂ) (k : ℕ) :
    ‖f x‖ ≤ 17 * (K + 1) * (M / ((2 : ℝ) ^ k) ^ 2 + (2 : ℝ) ^ k * ε) := by
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  apply h.estimate he x k (by positivity)
  apply (sum_inj _ (fun i ↦ x + address p q i)
    (fun _ _ he ↦ hp (add_left_cancel he)) hf hm).trans
  push_cast
  rw [show ((2 : ℝ) ^ k) ^ 2 * (9 * (M / ((2 : ℝ) ^ k) ^ 2)) = 9 * M by field_simp]
  linarith

end

end TDCSG.Walls.TriangleFilter

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterDyadic

/-!
# From pointwise torus majorants to coefficient bounds
-/

@[expose] public section

namespace TDCSG.Walls.TriangleFilter

open Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {P Q : Poly} {K : ℝ}

/-- A two-dimensional mean bound on the dyadic remainder. -/
structure Decay (P Q : Poly) (K : ℝ) : Prop where
  pos : 0 < K
  left : Inside P 1
  right : Inside Q 1
  bound : ∀ X Y : ℂ, ∀ hX : ‖X‖ = 1, ∀ hY : ‖Y‖ = 1, ‖ev X Y hX hY P‖ ≤ 1
  adj : ∀ X Y : ℂ, ∀ hX : ‖X‖ = 1, ∀ hY : ‖Y‖ = 1,
    ev X Y hX hY Q = conj (ev X Y hX hY P)
  mean : ∀ k L : ℕ, ∀ hL : 0 < L, 2 ^ k ≤ L →
    ((2 ^ k : ℕ) : ℝ) ^ 2 * ∑ j ∈ grid L, ‖sample hL j (remainder P Q k)‖ ≤ K * L ^ 2

theorem Decay.coeff (h : Decay P Q K) (k : ℕ) {i : Index}
    (hi : i ∈ (remainder P Q k).coeff.support) :
    ‖(remainder P Q k).coeff i‖ ≤ K / ((2 ^ k : ℕ) : ℝ) ^ 2 := by
  let L := 16 * 2 ^ k + 1
  have hL : 0 < L := Nat.succ_pos _
  have hc := coefficient hL (r := 4 * 2 ^ k) (by unfold L; omega)
    (remainder_inside h.left h.right k) hi
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (L : ℝ) ^ 2 by positivity)
  rw [mul_comm _ (((2 ^ k : ℕ) : ℝ) ^ 2), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (h.mean k L hL (by unfold L; omega))

theorem Decay.energy (h : Decay P Q K) (k : ℕ) :
    ∑ i ∈ (increment P Q k).coeff.support, ‖(increment P Q k).coeff i‖ ^ 2 ≤ 4 * K := by
  let L := 16 * 2 ^ k + 1
  have hL : 0 < L := Nat.succ_pos _
  apply le_of_mul_le_mul_right _ (show 0 < (L : ℝ) ^ 2 by positivity)
  rw [← parseval hL (r := 8 * 2 ^ k) (by unfold L; omega) (increment_inside h.left h.right k)]
  refine (sum_le_sum fun j _ ↦
    increment_bound (h.bound _ _ (norm_root hL j.1) (norm_root hL j.2))
      (h.adj _ _ _ _) k).trans ?_
  rw [← mul_sum, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.mean k L hL (by unfold L; omega)) (by norm_num)

theorem card_interval (r : ℕ) : (Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
  rw [Int.card_Icc]
  omega

theorem Decay.mass (h : Decay P Q K) (k : ℕ) :
    ∑ i ∈ (increment P Q k).coeff.support, ‖(increment P Q k).coeff i‖ ≤
      17 * (K + 1) * ((2 ^ k : ℕ) : ℝ) := by
  have hk := h.pos
  have hs := card_le_card (increment_inside h.left h.right k)
  rw [box, card_product, card_interval, ← sq] at hs
  have hn : 0 < 2 ^ k := by positivity
  have ht : ((increment P Q k).coeff.support.card : ℝ) ≤
      (17 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
    exact_mod_cast hs.trans (Nat.pow_le_pow_left (show 2 * (8 * 2 ^ k) + 1 ≤ 17 * 2 ^ k by omega) 2)
  have hu := (h.energy k).trans (show 4 * K ≤ (K + 1) ^ 2 by nlinarith [sq_nonneg (K - 1)])
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  have hv := sum_mul_sq_le_sq_mul_sq (increment P Q k).coeff.support
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖(increment P Q k).coeff i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hv
  refine hv.trans ((mul_le_mul ht hu (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity)).trans_eq ?_)
  ring

/-- Separate geometric-sum majorants for the two circle variables. -/
def Axis (P : Poly) (A : ℝ) (flip : Bool) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ z w : ℂ, ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
    ∀ X Y : ℂ, ∀ hX : ‖X‖ = 1, ∀ hY : ‖Y‖ = 1, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (n : ℝ) ^ 2 * ‖ev X Y hX hY P‖ ^ 2 * t ≤ 1 →
        let V := if flip then Y else X
        (n : ℝ) ^ 2 * t ≤ A * (‖∑ k ∈ range n, (z * V) ^ k‖ ^ 2 + ‖∑ k ∈ range n, (w * V) ^ k‖ ^ 2)

private def kernel (n L : ℕ) (A : ℝ) (z w : ℂ) (j : ℕ) :=
  A * (‖∑ k ∈ range n, (z * root L j) ^ k‖ ^ 2 + ‖∑ k ∈ range n, (w * root L j) ^ k‖ ^ 2)

private theorem kernel_sum {n L : ℕ} (hn : n ≤ L) (hL : 0 < L)
    {A : ℝ} (ha : 0 < A) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∑ j ∈ range L, kernel n L A z w j ≤ A * (n * (L : ℝ) + n * (L : ℝ)) := by
  unfold kernel
  rw [← mul_sum, sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (geometric hn hL hz) (geometric hn hL hw)) ha.le

theorem of_axes (hp : Inside P 1) (hq : Inside Q 1)
    (hb : ∀ X Y : ℂ, ∀ hX : ‖X‖ = 1, ∀ hY : ‖Y‖ = 1, ‖ev X Y hX hY P‖ ≤ 1)
    (hs : ∀ X Y : ℂ, ∀ hX : ‖X‖ = 1, ∀ hY : ‖Y‖ = 1,
      ev X Y hX hY Q = conj (ev X Y hX hY P))
    {A B : ℝ} (ha : 0 < A) (hb' : 0 < B) (hx : Axis P A false) (hy : Axis P B true) :
    Decay P Q (4 * A * B) := by
  refine ⟨by positivity, hp, hq, hb, hs, ?_⟩
  intro k L hL hn
  let n := 2 ^ k
  have hn' : 0 < n := by unfold n; positivity
  obtain ⟨z, w, hz, hw, h₁⟩ := hx n hn'
  obtain ⟨z', w', hz', hw', h₂⟩ := hy n hn'
  let F := kernel n L A z w
  let G := kernel n L B z' w'
  have h (j : ℕ × ℕ) :
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ‖sample hL j (remainder P Q k)‖) ≤ F j.1 * G j.2 := by
    have hu := norm_root hL j.1
    have hv := norm_root hL j.2
    obtain ⟨t, ht, ht₀, ht₁, hu'⟩ := low_bounds (hb _ _ hu hv) (hs _ _ hu hv) k
    rw [sample, remainder, map_pow, ht, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [show (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * t ^ 2) = ((n : ℝ) ^ 2 * t) * ((n : ℝ) ^ 2 * t) by ring]
    exact mul_le_mul (h₁ _ _ hu hv t ht₀ ht₁ hu') (h₂ _ _ hu hv t ht₀ ht₁ hu')
      (by positivity) (by unfold F kernel; positivity)
  have hf := kernel_sum hn hL ha hz hw
  have hg := kernel_sum hn hL hb' hz' hw'
  have hg₀ : 0 ≤ ∑ j ∈ range L, G j := sum_nonneg fun _ _ ↦ by unfold G kernel; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 2 by positivity)
  rw [mul_sum, mul_sum]
  refine (sum_le_sum (s := grid L) (fun j _ ↦ h j)).trans ?_
  rw [grid, sum_product, ← sum_mul_sum]
  refine (mul_le_mul hf hg hg₀ (by positivity)).trans_eq ?_
  unfold n
  ring

end

end TDCSG.Walls.TriangleFilter

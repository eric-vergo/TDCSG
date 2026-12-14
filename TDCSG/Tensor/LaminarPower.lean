/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerBound
public import TDCSG.Tensor.LaminarPowerRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous rank recovery for two errors at large congruence exponents

The approximating sum lies on a dyadic mesh. One error has small relative
Frobenius length, the other has arbitrary size and is divisible by a large
power of two. No single cut needs to split all labels. The grid
condition applies to the sum and allows arbitrary individual terms.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open WithLp

/-- The price of clearing the joint denominator and the input mesh. -/
def Large (b q h l : ℕ) (M : ℝ) : Prop :=
  let t := 4 * h * l
  (2 : ℝ) ^ b * 4 * (t : ℝ) ^ (2 * h) * M < 2 ^ q

private theorem threshold {b q h l t : ℕ} {y : ℝ} (ht : t = 4 * h * l)
    (hh : 0 < h) (hl : 0 < l) (hy : 0 ≤ y) (hq : Large b q h l (y ^ 2)) :
    (↑(t.factorial ^ h) : ℝ) * (3 / 2 * y) ^ t <
      ‖((2 : ℂ) ^ b)⁻¹‖ ^ t * (↑(2 ^ (q + b) : ℕ) : ℝ) ^ (2 * (h * l)) := by
  let d := 2 * (h * l)
  have ht' : t = 2 * d := by unfold d; rw [ht]; ring
  have hf : (↑(t.factorial ^ h) : ℝ) ≤ ((t : ℝ) ^ h) ^ t := by
    rw [← pow_mul, mul_comm h, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left t.factorial_le_pow h
  have hbase : ((t : ℝ) ^ h * (2 * y)) ^ 2 <
      ((2 : ℝ) ^ b)⁻¹ ^ 2 * 2 ^ (q + b) := by
    have he : ((2 : ℝ) ^ b)⁻¹ ^ 2 * 2 ^ (q + b) = 2 ^ q / 2 ^ b := by
      rw [pow_add]
      field_simp
    rw [he, lt_div_iff₀ (by positivity)]
    unfold Large at hq
    dsimp at hq
    rw [← ht, mul_comm 2 h, pow_mul] at hq
    convert hq using 1
    ring
  have hn := pow_lt_pow_left₀ hbase (by positivity) (by unfold d; positivity : d ≠ 0)
  rw [norm_inv, norm_pow, Complex.norm_ofNat]
  push_cast at hf ⊢
  refine (mul_le_mul hf (pow_le_pow_left₀ (by positivity)
    (show 3 / 2 * y ≤ 2 * y by linarith) t) (by positivity) (by positivity)).trans_lt ?_
  rw [← mul_pow]
  rw [← pow_mul _ 2 d, mul_pow (((2 : ℝ) ^ b)⁻¹ ^ 2), ← pow_mul _ 2 d, ← ht'] at hn
  exact hn

private theorem tail {t k : ℕ} (ht : t = 4 * k) (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    4 * ((2 : ℝ) ^ t * ((1 / 256) ^ k * (3 / 2 * y) ^ t)) < 3 * y ^ t := by
  have h : (2 : ℝ) ^ t * ((1 / 256) ^ k * (3 / 2 * y) ^ t) =
      (81 / 256) ^ k * y ^ t := by
    rw [ht, pow_mul, pow_mul, pow_mul, mul_pow]
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    ring
  rw [h, ← mul_assoc]
  have hle := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 81 / 256 by norm_num)
    (by norm_num) hk
  rw [pow_one] at hle
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

variable {F J C K : Type*} [Fintype F] [Fintype J] [Nonempty J] [Fintype K]
    [Fintype C] [Nonempty C] (p : F → K) (L : K → Type*) [∀ i, Fintype (L i)]
    [∀ i, Nonempty (L i)] {S : C → Set F}

open Classical in
omit [Nonempty J] in
/-- Every assignment of terms to cuts must spend more than the specified
rank budget at one cut. -/
theorem assigned (T : J → (∀ i, L (p i)) → ℂ) (hs : Compatible S)
    {l b q : ℕ} (hl : 0 < l) (hd : ∀ c, width p L (S c) ^ 2 ≤ l)
    (hq : Large b q (Fintype.card C) l (mass (shared ℂ p L)))
    (G E : (∀ i, L (p i)) → ℂ) (he : shared ℂ p L = ∑ j, T j + G + E)
    (hz : Grid ((2 : ℂ) ^ b)⁻¹ (∑ j, T j)) (hg : Grid (2 ^ q) G)
    (hm : 256 ^ 2 * mass E ≤ mass (shared ℂ p L))
    (c : J → C) :
    ∃ k, width p L (S k) < 2 ^ (16 * Fintype.card C) *
      ∑ j ∈ univ.filter (fun j ↦ c j = k), (flatten (T j) (S (c j))).rank := by
  by_contra! hn
  let h := Fintype.card C
  let t := 4 * h * l
  let Y := shared ℂ p L
  let Z := ∑ j, T j
  let r := fun k ↦ ∑ j ∈ univ.filter (fun j ↦ c j = k), (flatten (T j) (S (c j))).rank
  let P := joint (I := Fin t) (fun i ↦ L (p i)) hs l r univ
  have hh : 0 < h := Fintype.card_pos
  have ht : Fintype.card (Fin t) = 4 * h * l := Fintype.card_fin _
  have hy : 0 < size Y := by
    have hsq : 0 < size Y ^ 2 := by
      rw [size_shared_sq p L ∅]
      unfold width
      positivity
    exact lt_of_le_of_ne (size_nonneg _) (fun he ↦ by rw [← he] at hsq; simp at hsq)
  have hlow : 3 * size Y ^ Fintype.card (Fin t) ≤ 4 * size (P (copies (Fin t) Y)) :=
    retained_length p L hs r hl ht hd hn
  let Q := 2 ^ (q + b)
  have hG : Grid (((2 : ℂ) ^ b)⁻¹ * Q) G := by
    simpa [Q, pow_add, mul_comm ((2 : ℂ) ^ q), ← mul_assoc] using hg
  have hE : Grid ((2 : ℂ) ^ b)⁻¹ E := by
    have hY : Grid ((2 : ℂ) ^ b)⁻¹ Y := by
      intro x
      unfold Y shared
      split
      · exact ⟨2 ^ b, by simp⟩
      · exact ⟨0, by simp⟩
    have hg' : Grid ((2 : ℂ) ^ b)⁻¹ G := by
      intro x
      obtain ⟨z, hz'⟩ := hG x
      exact ⟨Q * z, by simp [hz', mul_assoc]⟩
    have he' : E = Y - Z - G := by unfold Y Z; rw [he]; abel
    rw [he']
    exact (hY.sub hz).sub hg'
  have hlen (X : (∀ i, L (p i)) → ℂ) : size X ^ 2 = mass X := by
    rw [size, PiLp.norm_sq_eq_of_L2]
    rfl
  have he' : 256 * size E ≤ size Y := by
    apply le_of_sq_le_sq _ hy.le
    rw [mul_pow, hlen, hlen]
    exact hm
  have hsum : size (Z + G) ≤ 3 / 2 * size Y := by
    have heq : Z + G = Y - E := by unfold Y Z; rw [he, add_sub_cancel_right]
    rw [heq, size, toLp_sub]
    exact (norm_sub_le _ _).trans (show size Y + size E ≤ _ from by linarith)
  have hP : Reject P Z (h * l) := joint_reject hs l r T c (fun _ ↦ le_rfl)
  have hi : Integral ((Fintype.card (Fin t)).factorial ^ h) P := by
    simpa only [card_univ] using joint_integral (I := Fin t) (D := fun i ↦ L (p i)) hs l r univ
  have hq' : Large b q h l (size Y ^ 2) := (hlen Y).symm ▸ hq
  have hu := hP.bound (k := h * l) (η := 1 / 256) hi
    (pow_pos (Nat.factorial_pos _) _) (joint_norm hs l r univ)
    (show h * l + 2 * (h * l) + h * l ≤ Fintype.card (Fin t) from by rw [ht]; ring_nf; exact le_rfl)
    hE hz hG (by linarith : size E ≤ 1 / 256 * (3 / 2 * size Y)) hsum
    (by norm_num) (by norm_num) (threshold ht hh hl hy.le hq')
  have heq : E + (Z + G) = Y := (add_comm _ _).trans he.symm
  rw [heq] at hu
  have ht' : Fintype.card (Fin t) = 4 * (h * l) := by rw [ht, mul_assoc]
  exact (tail ht' (Nat.mul_pos hh hl) hy).not_ge
    (hlow.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))

open Classical in
/-- A single summand retains a constant fraction divided by the number of
summands at every cut of the laminar family. -/
theorem recovery (T : J → (∀ i, L (p i)) → ℂ) (hs : Compatible S)
    {l b q : ℕ} (hl : 0 < l) (hd : ∀ c, width p L (S c) ^ 2 ≤ l)
    (hq : Large b q (Fintype.card C) l (mass (shared ℂ p L)))
    (G E : (∀ i, L (p i)) → ℂ) (he : shared ℂ p L = ∑ j, T j + G + E)
    (hz : Grid ((2 : ℂ) ^ b)⁻¹ (∑ j, T j)) (hg : Grid (2 ^ q) G)
    (hm : 256 ^ 2 * mass E ≤ mass (shared ℂ p L)) :
    Recovery (shared ℂ p L) T S ((2 : ℝ) ^ (16 * Fintype.card C))⁻¹ := by
  unfold Recovery
  by_contra! hn
  choose c hc using hn
  obtain ⟨k, hk⟩ := assigned p L T hs hl hd hq G E he hz hg hm c
  let m := (Fintype.card J : ℝ)
  let A := (2 : ℝ) ^ (16 * Fintype.card C)
  have hm' : 0 < m := by unfold m; positivity
  have ha : 0 < A := by unfold A; positivity
  have hb (j : J) (_ : j ∈ univ) : (if c j = k then
      ((flatten (T j) (S (c j))).rank : ℝ) else 0) ≤ (width p L (S k) : ℝ) / A / m := by
    split
    next hc' =>
      have h := hc j
      rw [(shared_blocks ℂ p L (S (c j))).rank, hc', inv_mul_eq_div] at h
      rw [hc', le_div_iff₀ hm', mul_comm]
      exact h.le
    · unfold width
      positivity
  have h := sum_le_sum hb
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne',
    ← sum_filter, le_div_iff₀ ha, mul_comm] at h
  apply hk.not_ge
  unfold A at h
  exact_mod_cast h

end

end TDCSG.Tensor.Laminar.Power

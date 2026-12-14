/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPower
public import TDCSG.Tensor.Laminar
import Mathlib.Tactic.Linarith

/-!
# Tree prices for two errors

The price lower bound belongs to one of the actual sources, whose
sites, alphabets and label pattern may depend on the summand.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open Real Filter Topology

variable {P F I C : Type*} [Fintype P] [Fintype F] [Fintype I] [Fintype C] [Nonempty C]
    (a : F → P) (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)]
    [∀ i, Nonempty (L i)] {S : C → Set P} (w : C → ℝ)

section

variable {J : Type*} [Fintype J] [Nonempty J]
    {V K : J → Type*} [∀ j, Fintype (V j)] [∀ j, Fintype (K j)]
    (d : ∀ j, V j → P) (u : ∀ j, V j → K j) (B : ∀ j, K j → Type*)
    [∀ j i, Fintype (B j i)] [∀ j i, Nonempty (B j i)]

open Classical in
/-- The loss is the total edge length times `log₂ m + 16 h`. -/
theorem price_bound (T : J → (∀ i, L (p i)) → ℂ) (hs : Compatible S)
    (hw : ∀ c, 0 ≤ w c)
    (ht : ∀ j, Restricts (d j) (shared ℂ (u j) (B j)) a (T j))
    {l b q : ℕ} (hl : 0 < l) (hd : ∀ c, width p L (a ⁻¹' S c) ^ 2 ≤ l)
    (hq : Large b q (Fintype.card C) l (mass (shared ℂ p L)))
    (G E : (∀ i, L (p i)) → ℂ) (he : shared ℂ p L = ∑ j, T j + G + E)
    (hz : Grid ((2 : ℂ) ^ b)⁻¹ (∑ j, T j)) (hg : Grid (2 ^ q) G)
    (hm : 256 ^ 2 * mass E ≤ mass (shared ℂ p L)) :
    ∃ j, price a p L S w ≤ price (d j) (u j) (B j) S w +
      (∑ c, w c) * (logb 2 (Fintype.card J) + 16 * Fintype.card C) := by
  obtain ⟨j, hj⟩ := recovery p L T (hs.preimage a) hl hd hq G E he hz hg hm
  refine ⟨j, ?_⟩
  rw [price_eq, price_eq, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun c _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw c)
  have hr := (hj c).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((ht j).rank_le (S c))) (Nat.cast_nonneg _))
  let N := (2 : ℝ) ^ (16 * Fintype.card C)
  have hN : logb 2 N = 16 * Fintype.card C := by
    unfold N
    rw [logb_pow, logb_self_eq_one (by norm_num)]
    norm_num
  unfold logRank
  rw [← hN, ← logb_mul (by positivity) (by unfold N; positivity),
    ← logb_mul (by rw [rank_shared]; positivity) (by unfold N; positivity)]
  apply logb_le_logb_of_le (by norm_num) (by rw [rank_shared]; positivity)
  rw [inv_mul_le_iff₀ (by positivity)] at hr
  convert hr using 1
  unfold N
  ring

end

omit [Fintype P] [Fintype F] [Nonempty C] [∀ i, Nonempty (L i)] in
theorem price_power (k : ℕ) :
    price a p (fun i ↦ Fin k → L i) S w = k * price a p L S w := by
  unfold price
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb_pow]
  ring

open Classical in
/-- At fixed sites a subexponential sum of unrelated source restrictions
has a source paying the full tree price per copy, up to any positive slack.
The large-modulus condition is imposed only eventually. -/
theorem price_limit {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, Nonempty (J k)]
    {V K : ∀ k, J k → Type*} [∀ k j, Fintype (V k j)] [∀ k j, Fintype (K k j)]
    (d : ∀ k j, V k j → P) (u : ∀ k j, V k j → K k j) (B : ∀ k j, K k j → Type*)
    [∀ k j i, Fintype (B k j i)] [∀ k j i, Nonempty (B k j i)]
    (T : ∀ k, J k → (∀ i, Fin k → L (p i)) → ℂ) (hs : Compatible S)
    (hw : ∀ c, 0 ≤ w c)
    (ht : ∀ k j, Restricts (d k j) (shared ℂ (u k j) (B k j)) a (T k j))
    {l b q : ℕ → ℕ} (hl : ∀ᶠ k in atTop, 0 < l k)
    (hd : ∀ᶠ k in atTop, ∀ c, width p (fun i ↦ Fin k → L i) (a ⁻¹' S c) ^ 2 ≤ l k)
    (hq : ∀ᶠ k in atTop, Large (b k) (q k) (Fintype.card C) (l k)
      (mass (shared ℂ p (fun i ↦ Fin k → L i))))
    (G E : ∀ k, (∀ i, Fin k → L (p i)) → ℂ)
    (he : ∀ k, shared ℂ p (fun i ↦ Fin k → L i) = ∑ j, T k j + G k + E k)
    (hz : ∀ k, Grid ((2 : ℂ) ^ b k)⁻¹ (∑ j, T k j)) (hg : ∀ k, Grid (2 ^ q k) (G k))
    (hm : ∀ᶠ k in atTop, 256 ^ 2 * mass (E k) ≤ mass (shared ℂ p (fun i ↦ Fin k → L i)))
    (hj : Tendsto (fun k ↦ logb 2 (Fintype.card (J k)) / k) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ j, (k : ℝ) * (price a p L S w - η) ≤
      price (d k j) (u k j) (B k j) S w := by
  let W := ∑ c, w c
  let H := 16 * (Fintype.card C : ℝ)
  have hlim : Tendsto (fun k ↦ W * (logb 2 (Fintype.card (J k)) / k + H / k))
      atTop (𝓝 0) := by
    simpa using (hj.add ((tendsto_const_nhds (x := H)).div_atTop
      tendsto_natCast_atTop_atTop)).const_mul W
  filter_upwards [hl, hd, hq, hm, hlim.eventually (gt_mem_nhds hη),
    eventually_gt_atTop 0] with k hl' hd' hq' hm' hsmall hk
  obtain ⟨j, h⟩ := price_bound a p (fun i ↦ Fin k → L i) w (d k) (u k) (B k)
    (T k) hs hw (ht k) hl' hd' hq' (G k) (E k) (he k) (hz k) (hg k) hm'
  refine ⟨j, ?_⟩
  rw [price_power] at h
  change W * (logb 2 (Fintype.card (J k)) / k + H / k) < η at hsmall
  rw [← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hsmall
  unfold W H at hsmall
  linarith

end

end TDCSG.Tensor.Laminar.Power

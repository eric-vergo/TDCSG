/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RobustWire
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The two-site wire length per copy

The retained fraction tends to one. Taking the largest summand loses at
most the logarithm of the number of summands, negligible per copy.
-/

@[expose] public section

open Filter Topology Finset

namespace TDCSG.Tensor

/-- Both relative losses vanish even when the congruence exponent stays bounded. -/
theorem tendsto_retained {b q : ℕ → ℕ} {ε : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    (hε : ∀ n, 0 ≤ ε n) (hb : Tendsto (fun n ↦ (b n : ℝ) / q n) atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ retained (b n) (q n) (ε n)) atTop (𝓝 1) := by
  let L := fun n ↦ Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))
  have h₁ : Tendsto (fun n ↦ 1 - ε n ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)
  have hl : Tendsto L atTop (𝓝 0) := by
    have h := (he.div h₁.sqrt (by simp)).const_add 1
    simpa [L] using h.logb (b := 2) (by simp)
  have hd : Tendsto (fun n ↦ L n / q n) atTop (𝓝 0) := by
    have hp : ∀ n, 0 ≤ L n := fun n ↦ Real.logb_nonneg (by norm_num)
      (le_add_of_nonneg_right (div_nonneg (hε n) (Real.sqrt_nonneg _)))
    exact squeeze_zero (fun n ↦ div_nonneg (hp n) (by positivity))
      (fun n ↦ div_le_self (hp n) (Nat.one_le_cast.mpr (hq n))) hl
  have ht := (h₁.mul (hd.const_sub 1)).div (hb.const_add 1) (by norm_num)
  simp only [sub_zero, add_zero, mul_one, div_one] at ht
  refine ht.congr fun n ↦ ?_
  dsimp [retained, L]
  have hq' : 0 < (q n : ℝ) := by exact_mod_cast hq n
  field_simp

private theorem exists_long_wire {J : Type*} [Fintype J] (d : J → ℕ)
    {D n : ℕ} (hD : 0 < D)
    (hs : (D : ℝ) ^ n ≤ 2 * (↑(∑ j, d j) : ℝ)) :
    ∃ j, 0 < d j ∧ (n : ℝ) * Real.logb 2 D ≤
      1 + Real.logb 2 (Fintype.card J) + Real.logb 2 (d j) := by
  have hne : (univ : Finset J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, Nat.cast_zero, mul_zero] at hs
    exact (not_lt_of_ge hs) (by positivity)
  obtain ⟨j, _, hj⟩ := exists_max_image univ d hne
  have hsum : ∑ k, d k ≤ Fintype.card J * d j := by
    simpa using sum_le_sum hj
  have hn : (D : ℝ) ^ n ≤ 2 * (Fintype.card J : ℝ) * d j := by
    rw [mul_assoc, ← Nat.cast_mul]
    exact hs.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum) (by positivity))
  have hj' : 0 < d j := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hn
    exact (not_lt_of_ge hn) (by positivity)
  have hc : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) hn
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hl
  exact ⟨j, hj', hl⟩

/-- The two-site wire conclusion of Corollary 1.2 of *Arithmetic tensor geometry*. -/
theorem two_site_wire_bound : TwoSiteWireBound := by
  intro X Y J _ _ _ D ℓ b q ε d Z hD hℓ hq hε hb he hj ha hw η hη
  have hh := (tendsto_retained hq hε hb he).eventually
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  have ht : Tendsto (fun n : ℕ ↦ ℓ * (1 / (n : ℝ) + Real.logb 2 (Fintype.card (J n)) / n))
      atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).add hj).const_mul ℓ
  filter_upwards [hh, he.eventually (gt_mem_nhds zero_lt_one), ht.eventually (gt_mem_nhds hη),
    eventually_gt_atTop 0] with n hr hε' ht' hn
  have hs := (ha n).sum_ge (hw n) (hq n) (hε n) hε'
  rw [Nat.cast_pow] at hs
  have hm := (mul_le_mul_of_nonneg_right hr.le (show 0 ≤ (D : ℝ) ^ n by positivity)).trans hs
  obtain ⟨j, hj', hlog⟩ := exists_long_wire (d n) (n := n) hD (by linarith)
  refine ⟨j, hj', ?_⟩
  change ℓ * (1 / (n : ℝ) + Real.logb 2 (Fintype.card (J n)) / n) < η at ht'
  rw [← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at ht'
  linarith [mul_le_mul_of_nonneg_left hlog hℓ]

end TDCSG.Tensor

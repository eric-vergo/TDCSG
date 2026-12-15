/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PrincipalFloor
public import Mathlib.Data.Nat.Squarefree

/-!
# Exact certificates for principal ties below 0.758652

The upper comparison gives a tie for the product of odd primes through 52.
The lower comparison makes any differing digit through 47 too expensive.
Both cutoffs give the same product.
-/

@[expose] public section

namespace TDCSG.Continuation.PriceFloor

open Finset PrincipalFloor ExceptionalReading

/-- The product of the odd primes through 47. -/
theorem oddLevel_47 : oddLevel 47 = 307444891294245705 := by decide +kernel

/-- The primes through 52 give the same odd product as through 47. -/
theorem oddLevel_52 : oddLevel 52 = oddLevel 47 := by decide +kernel

/-- The totient is the product of one less than each of the odd prime factors. -/
theorem totient_oddLevel_47 : (oddLevel 47).totient = 85287729364992000 := by
  let s := (range 48).filter fun p ↦ p.Prime ∧ p ≠ 2
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp ↦ (mem_filter.mp hp).2.1
  have hpos : 0 < ∏ p ∈ s, p := oddLevel_pos 47
  change (∏ p ∈ s, p).totient = _
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hs,
    Nat.div_self hpos, one_mul]
  decide +kernel

set_option maxRecDepth 4096 in
/-- The gap at the cutoff exceeds the geometric tail after index 52. -/
theorem tail_lt_gap :
    let y : ℝ := 758652 / 1000000
    y ^ 53 / (1 - y) < y / (1 - y ^ 2) - dyadic y := by
  let y : ℝ := 758652 / 1000000
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [y]
  refine lt_of_lt_of_le ?_ (sub_le_sub_left (dyadic_bounds hy 6).2 _)
  norm_num [sum_range_succ, y]

set_option maxRecDepth 4096 in
private theorem gap_at_cutoff :
    let y : ℝ := 758652 / 1000000
    y / (1 - y ^ 2) - dyadic y < (758651 / 1000000 : ℝ) ^ 47 := by
  let y : ℝ := 758652 / 1000000
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [y]
  refine lt_of_le_of_lt (sub_le_sub_left (dyadic_bounds hy 6).1 _) ?_
  norm_num [sum_range_succ, y]

private theorem gap_mono {x y : ℝ} (hx : threshold < x) (hxy : x ≤ y) (hy : y < 1) :
    x / (1 - x ^ 2) - dyadic x ≤ y / (1 - y ^ 2) - dyadic y := by
  have hx0 := threshold_mem.1.trans hx
  have hy0 := hx0.trans_le hxy
  have h := strictAntiOn_comparison.antitoneOn ⟨hx0, hxy.trans_lt hy⟩ ⟨hy0, hy⟩ hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hb : (1 + y) * x ^ 2 ≤ (1 + x) * y ^ 2 := by
    have he : 0 ≤ (y - x) * (x + y + x * y) :=
      mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    linarith
  have hd := (above ⟨hx, hxy.trans_lt hy⟩).le
  apply le_of_mul_le_mul_left _ (show 0 < (1 + y) * x ^ 2 by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hd)]

/-- Any weight between the threshold and the cutoff has gap less than its 47th power. -/
theorem gap_lt_pow {x : ℝ} (hx : threshold < x) (hux : x ≤ 758652 / 1000000) :
    x / (1 - x ^ 2) - dyadic x < x ^ 47 := by
  have hg := (gap_mono hx hux (by norm_num)).trans_lt gap_at_cutoff
  exact hg.trans_le (pow_le_pow_left₀ (by norm_num) (bounds.1.trans hx).le 47)

/-- The odd prime product and level two really tie below the cutoff. -/
theorem crossing :
    ∃ x ∈ Set.Ioo threshold (758652 / 1000000), collision (oddLevel 47) 2 x := by
  rw [← oddLevel_52]
  let y : ℝ := 758652 / 1000000
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [y]
  apply oddLevel_crossing (y := y) ⟨bounds.2, hy.2⟩
  rw [principal_two hy]
  have h := (oddLevel_gap 52 hy).2.trans_lt tail_lt_gap
  linarith only [h]

end TDCSG.Continuation.PriceFloor

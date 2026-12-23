/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.PriceFloor

/-!
# Replay of the exact principal tie certificates
-/

namespace PriceFloorChecks

open Finset TDCSG.Continuation
open PrincipalFloor PriceFloor

/-- The full odd prime list for both cutoffs in the floor calculation. -/
theorem prime_factors :
    ((range 48).filter fun p ↦ p.Prime ∧ p ≠ 2) =
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} := by decide +kernel

/-- The attaining pair has an algebraic irrational tie in the certified interval. -/
theorem attaining_pair :
    ∃ x ∈ Set.Ioo threshold (758652 / 1000000),
      collision 307444891294245705 2 x ∧ IsAlgebraic ℚ x ∧ Irrational x := by
  obtain ⟨x, hx, h⟩ := crossing
  rw [oddLevel_47] at h
  exact ⟨x, hx, h, h.algebraic⟩

set_option maxRecDepth 4096 in
/-- A much smaller pair has a tie before 19/25, strictly beyond the floor cutoff. -/
theorem smaller_pair :
    ∃ x ∈ Set.Ioo (758652 / 1000000 : ℝ) (19 / 25), collision 111546435 2 x := by
  let y : ℝ := 19 / 25
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [y]
  have hty : threshold < y := bounds.2.trans (by norm_num [y])
  have htail : dyadic y + y ^ 26 / (1 - y) < y / (1 - y ^ 2) := by
    refine (add_le_add_left (dyadic_bounds hy 6).2 _).trans_lt ?_
    norm_num [sum_range_succ, y]
  have hreading : ExceptionalReading.principal (oddLevel 25) y <
      ExceptionalReading.principal 2 y := by
    rw [principal_two hy]
    linarith only [(oddLevel_gap 25 hy).2, htail]
  obtain ⟨x, hx, h⟩ := oddLevel_crossing ⟨hty, hy.2⟩ hreading
  rw [show oddLevel 25 = 111546435 by decide +kernel] at h
  refine ⟨x, ⟨?_, hx.2⟩, h⟩
  by_contra! hc
  rcases level_divisibility h hc with hn | hm
  · have hd := hn.1
    rw [oddLevel_47] at hd
    exact (by decide : ¬307444891294245705 ∣ 111546435) hd
  · have hd := hm.1
    rw [oddLevel_47] at hd
    exact (by decide : ¬307444891294245705 ∣ 2) hd

#print axioms oddLevel_47
#print axioms oddLevel_52
#print axioms totient_oddLevel_47
#print axioms tail_lt_gap
#print axioms gap_lt_pow
#print axioms crossing
#print axioms level_divisibility
#print axioms least_max_level
#print axioms least_max_degree
#print axioms prime_factors
#print axioms attaining_pair
#print axioms smaller_pair

end PriceFloorChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation

/-!
# Controls for the sharp principal threshold
-/

namespace PrincipalFloorChecks

open TDCSG.Continuation.ExceptionalReading TDCSG.Continuation.PrincipalFloor
open Finset Filter Topology

set_option maxRecDepth 4096 in
/-- The first 64 divisibility tests suffice to put a tie in the certified millionth. -/
theorem nearby :
    ∃ x ∈ Set.Ioo threshold (758652 / 1000000),
      collision 58644190679703485491635 2 x ∧ IsAlgebraic ℚ x ∧ Irrational x := by
  let y : ℝ := 758652 / 1000000
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [y]
  have he : principal (oddLevel 64) y < principal 2 y := by
    rw [principal_two hy]
    have h₁ := (dyadic_bounds hy 6).2
    have h₂ := (oddLevel_gap 64 hy).2
    have h₃ : (∑ i ∈ range 6, y ^ (2 ^ i : ℕ)) + y ^ (2 ^ 6 : ℕ) / (1 - y) +
        y ^ (64 + 1 : ℕ) / (1 - y) < y / (1 - y ^ 2) := by
      norm_num [sum_range_succ, y]
    exact ((sub_le_iff_le_add'.mp h₂).trans (add_le_add h₁ le_rfl)).trans_lt h₃
  obtain ⟨x, hx, hc⟩ := oddLevel_crossing ⟨bounds.2, hy.2⟩ he
  rw [show oddLevel 64 = 58644190679703485491635 by decide +kernel] at hc
  exact ⟨x, hx, hc, hc.algebraic⟩

/-- Repeated prime factors leave readings unchanged, even exactly at the threshold. -/
theorem same_support : principal 2 threshold = principal 64 threshold := by
  apply (principal_eq_iff (by decide) (by decide) ⟨threshold_mem.1, le_rfl⟩).mpr
  intro p hp
  rw [show 64 = 2 ^ 6 by decide]
  exact ⟨fun h ↦ dvd_pow h (by decide : 6 ≠ 0), hp.dvd_of_dvd_pow⟩

private theorem pair_crossing {n m : ℕ} {y : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hy : y ∈ Set.Ioo (19 / 25 : ℝ) 1) (hl : principal m (19 / 25) < principal n (19 / 25))
    (hu : principal n y < principal m y) :
    ∃ x ∈ Set.Ioo (19 / 25 : ℝ) y, collision n m x := by
  obtain ⟨x, hx, he⟩ := crossing hn hm (by norm_num) hy.2 hy.1
    (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hu))
  exact ⟨x, hx, hn, hm, inequivalent_of_ne (r := y) hu.ne,
    ⟨lt_trans (by norm_num) hx.1, hx.2.trans hy.2⟩, he⟩

/-- With first difference at three, both odd levels can tie beyond the cutoff. -/
theorem first_three : ∃ x ∈ Set.Ioo (19 / 25 : ℝ) 1, collision 385 3 x := by
  have hf : First 385 3 3 := by
    refine ⟨Nat.prime_three, by decide, by decide, ?_⟩
    intro i hi hi'
    interval_cases i <;> decide
  have hd : density 385 < density 3 := by
    rw [density, density, show Nat.totient 385 = 240 by decide +kernel,
      show Nat.totient 3 = 2 by decide]
    norm_num
  have ht := eventually_lt_of_density_lt (by decide : 0 < 385) (by decide : 0 < 3) hd
  obtain ⟨y, hy, hy'⟩ := (ht.and (Ioo_mem_nhdsLT (by norm_num : (19 / 25 : ℝ) < 1))).exists
  obtain ⟨x, hx, hc⟩ := pair_crossing (by decide : 0 < 385) (by decide : 0 < 3) hy'
    (hf.order (by decide) (by decide) (by decide) (by norm_num)) hy
  exact ⟨x, ⟨hx.1, hx.2.trans hy'.2⟩, hc⟩

/-- First difference at seven and an explicit upper witness. -/
theorem first_seven : ∃ x ∈ Set.Ioo (19 / 25 : ℝ) (99 / 100), collision 143 7 x := by
  have hf : First 143 7 7 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro i hi hi'
    interval_cases i <;> decide
  refine pair_crossing (by decide) (by decide) (by norm_num)
    (hf.order (by decide) (by decide) (by decide) (by norm_num)) ?_
  apply sub_pos.mp
  rw [show 143 = 11 * 13 by decide, prime_comparison (by decide) (by decide) (by decide)
    (by decide) (by norm_num)]
  norm_num [multiples]

/-- The unscaled fourth-power difference cannot furnish global monotonicity. -/
theorem block_control :
    (99 / 100 : ℝ) ^ 4 - (99 / 100 : ℝ) ^ 6 < (4 / 5 : ℝ) ^ 4 - (4 / 5 : ℝ) ^ 6 := by
  norm_num

#print axioms hasSum_dyadic
#print axioms strictAntiOn_comparison
#print axioms dyadic_bounds
#print axioms bounds
#print axioms threshold_eq
#print axioms below
#print axioms above
#print axioms dyadic_eq_iff
#print axioms hasSum_term
#print axioms dyadic_lt
#print axioms principal_two
#print axioms envelope
#print axioms oddLevel_coprime
#print axioms oddLevel_gap
#print axioms tendsto_oddLevel
#print axioms odd_even
#print axioms different_parity
#print axioms collision.algebraic
#print axioms oddLevel_crossing
#print axioms eventually_crossing
#print axioms oddLevel_infimum
#print axioms first_index
#print axioms restrict_prime
#print axioms unrestrict
#print axioms restricted_order
#print axioms First.order
#print axioms same_parity
#print axioms threshold_lt_of_mem
#print axioms sharp
#print axioms sInf_collisions
#print axioms principal_eq_iff
#print axioms transcendental_of_mahler
#print axioms nearby
#print axioms same_support
#print axioms first_three
#print axioms first_seven
#print axioms block_control

end PrincipalFloorChecks

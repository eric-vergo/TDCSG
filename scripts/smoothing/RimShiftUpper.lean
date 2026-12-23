/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Public checks for the cyclic rim deletion bound
-/

open TDCSG.Smoothing.Horseshoe.Rim
open TDCSG.Smoothing.Horseshoe.Rim.RimShift
open Filter
open scoped Topology

namespace RimShiftUpperChecks

theorem adjacent_starts_collide : Deletion.Collision ([0, 1, 2, 3, 4] : List ℕ)
    ([0, 1, 2, 3, 4].rotate 1) :=
  ⟨0, by decide, 4, by decide, by decide⟩

theorem even_starts_separate : ¬Deletion.Collision ([0, 1, 2, 3, 4] : List ℕ)
    ([0, 1, 2, 3, 4].rotate 2) := by
  intro h
  have hn : ¬Repeated ([0, 1, 2, 3, 4] : List ℕ) := by unfold Repeated; decide
  have he := eq_of_collision_even_rotate (t := ⟨0, by decide⟩) (u := ⟨1, by decide⟩) hn h
  exact (by decide : (0 : Fin 2) ≠ 1) he

theorem repeated_starts_can_collide : Repeated ([0, 1, 0, 1] : List ℕ) ∧
    Deletion.Collision ([0, 1, 0, 1] : List ℕ) ([0, 1, 0, 1].rotate 2) :=
  ⟨by unfold Repeated; decide, 0, by decide, 0, by decide, by decide⟩

theorem collision_after_rotation : Clash ([0, 1, 2, 3] : List ℕ) [2, 3, 0, 1] :=
  clash_of_collision_rotate (t := 0) (u := 2) ⟨3, by decide, 3, by decide, by decide⟩

theorem intermediate_nonempty_checked :
    ∃ A : Finset ℂ, 0 < A.card ∧ Closed largeStay (1 / 10000) (3 / 40000) 1 3 A ∧
      RimShift.Separated (1 / 10000) (3 / 40000) 1 3 A ∧
      A.card ≤ 8 * 7 ^ 4 / (2 * 23) + 16 * 8 ^ 3 := by
  have h := RimShift.intermediate_bounds (h := 1 / 10000) (ε := 3 / 40000) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨A, hs, hc, hl⟩ := h.2.1 2
  exact ⟨A, by by_contra! hn; norm_num [Nat.eq_zero_of_le_zero hn] at hl,
    hc, hs, closed_intermediate_card_le (by decide) hc hs⟩

theorem fine_nonempty_checked :
    ∃ A : Finset ℂ, 0 < A.card ∧ Closed id (1 / 10000) (1 / 80000) 1 3 A ∧
      RimShift.Separated (1 / 10000) (1 / 80000) 1 3 A ∧
      A.card ≤ 18 * 9 ^ 4 / (2 * 29) + 16 * 18 ^ 3 := by
  have h := RimShift.fine_bounds (h := 1 / 10000) (ε := 1 / 80000) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨A, hs, hc, hl⟩ := h.2.1 2
  exact ⟨A, by by_contra! hn; norm_num [Nat.eq_zero_of_le_zero hn] at hl,
    hc, hs, closed_fine_card_le (by decide) hc hs⟩

theorem intermediate_exception_ratio :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 4 * (8 : ℝ) ^ (N - N / 3) / 7 ^ N) atTop (𝓝 0) :=
  exceptional_ratio_tendsto_zero (by norm_num) (by norm_num)

theorem fine_exception_ratio :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 4 * (18 : ℝ) ^ (N - N / 3) / 9 ^ N) atTop (𝓝 0) :=
  exceptional_ratio_tendsto_zero (by norm_num) (by norm_num)

#print axioms clash_of_collision_rotate
#print axioms eq_of_collision_even_rotate
#print axioms repeated_card_le
#print axioms closed_code_card_le
#print axioms closed_intermediate_card_le
#print axioms closed_fine_card_le
#print axioms exceptional_ratio_tendsto_zero
#print axioms intermediate_nonempty_checked
#print axioms fine_nonempty_checked

end RimShiftUpperChecks

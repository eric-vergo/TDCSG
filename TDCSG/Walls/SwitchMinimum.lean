/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SwitchLength
public import TDCSG.Walls.Golden

/-!
# Fibonacci thresholds for the shortest physical projection

For nonzero weight-zero labels with switch length at most 2m, the shortest norm
is ‖1 − ζ‖ (φ − 1)^k whenever F_{k+2} ≤ m < F_{k+3}. Only the signed golden
roots at level k attain it.
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.Five.Label

theorem IsGoldenRoot.switchLength_eq {k : ℕ} {a : Label} (h : IsGoldenRoot k a) :
    switchLength a = 2 * Nat.fib (k + 2) := by
  obtain ⟨i, rfl | rfl⟩ := h <;> simp [switchLength_goldenRoot]

theorem norm_internal_le_switchLength (a : Label) : ‖internal a‖ ≤ switchLength a := by
  change ‖∑ j, (a j : ℂ) * dir j ^ 2‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  simp [switchLength, norm_pow]

/-- Both sides satisfy the same additive recurrence. -/
private theorem fib_le_internal_bound (k : ℕ) :
    2 * (Nat.fib (k + 3) : ℝ) ≤ 5 / 2 * φ ^ (k + 1) := by
  have hφ : 8 / 5 < φ := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  induction k using Nat.twoStepInduction with
  | zero => norm_num [Nat.fib_add_two]; linarith
  | one => norm_num [Nat.fib_add_two, Real.goldenRatio_sq]; linarith
  | more k h₀ h₁ =>
    rw [show k + 2 + 3 = k + 3 + 2 by omega, Nat.fib_add_two, Nat.cast_add,
      show k + 2 + 1 = k + 1 + 2 by omega, pow_add, Real.goldenRatio_sq]
    rw [pow_succ φ (k + 1)] at h₁
    linarith

/-- The closed physical ball at the stated radius cuts out precisely one level. -/
theorem switch_minimum_iff (k m : ℕ) (a : Label) (ha : weight a = 0) (hne : a ≠ 0)
    (hlo : Nat.fib (k + 2) ≤ m) (hhi : m < Nat.fib (k + 3)) :
    switchLength a ≤ 2 * m ∧ ‖proj a‖ ≤ shortChord * (φ - 1) ^ k ↔ IsGoldenRoot k a := by
  constructor
  · rintro ⟨hl, hp⟩
    have hbound : (switchLength a : ℝ) ≤ 2 * (Nat.fib (k + 3) : ℝ) := by
      exact_mod_cast (show switchLength a ≤ 2 * Nat.fib (k + 3) by omega)
    have hu := (norm_internal_le_switchLength a).trans (hbound.trans (fib_le_internal_bound k))
    rcases golden_two_minima k ha hne hp hu with h | h
    · exact h
    · rw [h.switchLength_eq, show k + 1 + 2 = k + 3 by omega] at hl
      omega
  · intro h
    rw [h.switchLength_eq, h.norm_proj]
    exact ⟨by omega, le_rfl⟩

end TDCSG.Five.Label

end

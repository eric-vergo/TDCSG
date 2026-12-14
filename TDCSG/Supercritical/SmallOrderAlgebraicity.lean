/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Algebraicity
public import TDCSG.Supercritical.EightCoverExact
public import TDCSG.Supercritical.TenCoverExact
public import TDCSG.Supercritical.TwelveCoverExact
public import TDCSG.Supercritical.Equality

/-!
# Distinct algebraic thresholds at orders eight, ten and twelve

For these equal orders the first infinite orbit precedes universal infinitude
on the overlap, which precedes universal infinitude on the union. The two
density infima coincide with the union threshold. This gives their values
without assuming density at the endpoint.
-/

public section

open TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Supercritical

private theorem small_order_admissible {n : ℕ} (hn : n = 8 ∨ n = 10 ∨ n = 12) :
    Admissible n n :=
  admissible_of_seven_le (by omega) (by omega)

/-- The three infinitude thresholds are distinct. Both density infima equal two. -/
theorem small_order_thresholds {n : ℕ} (hn : n = 8 ∨ n = 10 ∨ n = 12) :
    firstRadius n n < overlapSuperRadius n n ∧ overlapSuperRadius n n < 2 ∧
    superRadius n n = 2 ∧ denseRadius n n = 2 ∧ minimalRadius n n = 2 := by
  have ha := small_order_admissible hn
  have hs : firstRadius n n < overlapSuperRadius n n ∧ overlapSuperRadius n n < 2 := by
    rw [firstRadius_eq_criticalRadius]
    rcases hn with rfl | rfl | rfl
    · rw [criticalRadius_eight, overlapSuperRadius_eight]
      obtain ⟨hl, hu⟩ := Eight.sqrt_two_bounds
      exact ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith),
        (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
    · rw [criticalRadius_ten, overlapSuperRadius_ten, Real.goldenRatio]
      obtain ⟨hl, hu⟩ := TenCover.sqrt_five_bounds
      exact ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith),
        (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
    · rw [criticalRadius_twelve, overlapSuperRadius_twelve]
      obtain ⟨hl, hu⟩ := Twelve.sqrt_three_bounds
      exact ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith),
        (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
  have ht := (superRadius_eq_max_two_overlapSuperRadius ha).trans (max_eq_left hs.2.le)
  exact ⟨hs.1, hs.2, ht, (superRadius_eq_denseRadius ha).symm.trans ht,
    (superRadius_eq_minimalRadius ha).symm.trans ht⟩

private theorem algebraic_sqrt {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ √x := by
  rcases le_total 0 x with hx | hx
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    rwa [Real.sq_sqrt hx]
  · rw [Real.sqrt_eq_zero_of_nonpos hx]
    exact isAlgebraic_zero

private theorem algebraic_radical (a b c : ℕ) :
    IsAlgebraic ℚ (√((a : ℝ) - b * √(c : ℝ))) :=
  algebraic_sqrt ((isAlgebraic_natCast a).sub
    ((isAlgebraic_natCast b).mul (algebraic_sqrt (isAlgebraic_natCast c))))

theorem isAlgebraic_overlapSuperRadius_eight : IsAlgebraic ℚ (overlapSuperRadius 8 8) := by
  rw [overlapSuperRadius_eight]
  exact algebraic_radical 12 6 2

theorem isAlgebraic_overlapSuperRadius_ten : IsAlgebraic ℚ (overlapSuperRadius 10 10) := by
  rw [overlapSuperRadius_ten]
  exact algebraic_radical 34 14 5

theorem isAlgebraic_overlapSuperRadius_twelve : IsAlgebraic ℚ (overlapSuperRadius 12 12) := by
  rw [overlapSuperRadius_twelve]
  exact algebraic_radical 44 24 3

/-- At admissible orders, algebraicity of the overlap threshold passes through
the maximum with two to the union threshold and both density infima. -/
theorem isAlgebraic_union_thresholds_of_overlap {m n : ℕ} (ha : Admissible m n)
    (hu : IsAlgebraic ℚ (overlapSuperRadius m n)) :
    IsAlgebraic ℚ (superRadius m n) ∧ IsAlgebraic ℚ (denseRadius m n) ∧
      IsAlgebraic ℚ (minimalRadius m n) := by
  have ht : IsAlgebraic ℚ (superRadius m n) := by
    rw [superRadius_eq_max_two_overlapSuperRadius ha]
    rcases le_total (overlapSuperRadius m n) 2 with h | h
    · rw [max_eq_left h]
      exact isAlgebraic_natCast 2
    · rwa [max_eq_right h]
  rw [← superRadius_eq_denseRadius ha, ← superRadius_eq_minimalRadius ha]
  exact ⟨ht, ht, ht⟩

/-- All five normalized thresholds are algebraic over the rationals. -/
theorem isAlgebraic_small_order_thresholds {n : ℕ} (hn : n = 8 ∨ n = 10 ∨ n = 12) :
    IsAlgebraic ℚ (firstRadius n n) ∧ IsAlgebraic ℚ (overlapSuperRadius n n) ∧
    IsAlgebraic ℚ (superRadius n n) ∧ IsAlgebraic ℚ (denseRadius n n) ∧
    IsAlgebraic ℚ (minimalRadius n n) := by
  have hu : IsAlgebraic ℚ (overlapSuperRadius n n) := by
    rcases hn with rfl | rfl | rfl
    exacts [isAlgebraic_overlapSuperRadius_eight, isAlgebraic_overlapSuperRadius_ten,
      isAlgebraic_overlapSuperRadius_twelve]
  refine ⟨?_, hu, isAlgebraic_union_thresholds_of_overlap (small_order_admissible hn) hu⟩
  rw [firstRadius_eq_criticalRadius]
  rcases hn with rfl | rfl | rfl
  exacts [isAlgebraic_criticalRadius_eight, isAlgebraic_criticalRadius_ten,
    isAlgebraic_criticalRadius_twelve]

end TDCSG.Supercritical

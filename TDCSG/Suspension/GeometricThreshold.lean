/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.GeometricExamples

/-!
# The sharp threshold for strict rotation charts

Every phase has infinite orbit. A compact strict chart persists at some smaller
radius and therefore requires `criticalRadius n < s`. For eight and twelve this
condition is also sufficient with the prescribed phase speed and base point.
-/

public section

namespace TDCSG.Suspension

open Continuation CriticalRadius Metric Set
open scoped Real

variable {n : ℕ} {s τ : ℝ} {p : ℂ}

namespace StrictRotation

variable (C : StrictRotation n s p τ)

/-- Every starting phase has an infinite orbit under the actual disk group. -/
theorem infinite_orbit {t : ℝ} (ht : t ∈ Ico 0 1) :
    (orbit n n s s (C.point t)).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => C.point (Int.fract (t + k * τ))) ?_ ?_
  · intro i j hij
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp (C.point_injective hij)
    by_contra h
    have hn : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    apply (C.irrational.intCast_mul hn).ne_int m
    push_cast
    linear_combination hm
  · intro k
    induction k with
    | zero =>
      simpa [Int.fract_eq_self.mpr ht] using mem_orbit_self n n s s (C.point t)
    | succ k ih =>
      have hu : Int.fract (t + k * τ) ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have h := applyWord_mem_orbit (C.word (Int.fract (t + k * τ))) ih
      rw [C.applyWord_eq hu, Int.fract_fract_add] at h
      simpa [add_mul, add_assoc] using h

include C in
/-- Compactness makes the strict margin uniform for both words. -/
theorem exists_smaller : ∃ r < s, Nonempty (StrictRotation n r p τ) := by
  let f (z : ℂ) := max (wordCost n C.advance z) (wordCost n C.wrap z)
  have hc : Continuous f :=
    (lipschitzWith_wordCost _ _).continuous.max (lipschitzWith_wordCost _ _).continuous
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall p ‖C.span‖).exists_isMaxOn
    ⟨p, mem_closedBall_self (norm_nonneg _)⟩ hc.continuousOn
  obtain ⟨r, hr, hrs⟩ := exists_between (show f z < s from max_lt_iff.mpr (C.strict z hz))
  refine ⟨r, hrs, ⟨⟨C.span, C.advance, C.wrap, C.nonzero, C.unit, C.irrational, C.forward,
    C.backward, fun y hy => ?_⟩⟩⟩
  exact max_lt_iff.mp ((hmax hy).trans_lt hr)

include C in
theorem above_critical : criticalRadius n < s := by
  obtain ⟨r, hrs, ⟨D⟩⟩ := C.exists_smaller
  exact lt_of_le_of_lt (criticalRadius_le (infinite_GG_of_infinite_orbit
    (D.infinite_orbit (t := 0) ⟨le_rfl, one_pos⟩))) hrs

end StrictRotation

theorem eight_strictRotation_iff :
    Nonempty (StrictRotation 8 s Eight.pStar (1 / √2)) ↔ criticalRadius 8 < s := by
  constructor
  · rintro ⟨C⟩
    exact C.above_critical
  · intro hs
    obtain ⟨C, -⟩ := eight_strictRotation hs one_pos
    exact ⟨C⟩

theorem twelve_strictRotation_iff :
    Nonempty (StrictRotation 12 s Twelve.pStar (1 / (3 - √3))) ↔ criticalRadius 12 < s := by
  constructor
  · rintro ⟨C⟩
    exact C.above_critical
  · intro hs
    obtain ⟨C, -⟩ := twelve_strictRotation hs one_pos
    exact ⟨C⟩

end TDCSG.Suspension

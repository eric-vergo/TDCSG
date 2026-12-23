/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.MahlerTail
import TDCSG.Continuation.PrincipalFloor

/-!
# Controls for polynomial relations along a power orbit
-/

namespace MahlerTailChecks

open Filter Polynomial TDCSG.Continuation.Mahler TDCSG.Continuation.PrincipalFloor

/-- No relation at the actual threshold, even with a free starting value. -/
theorem dyadic_threshold (y : ℝ) :
    ¬∃ P, P ≠ 0 ∧ zeroTail 2 X threshold y P :=
  no_zeroTail_X (by decide) threshold_mem

/-- Removing the nonzero hypothesis makes the test vacuous. -/
theorem zero_relation (b : ℕ) (r : ℚ[X]) (x y : ℝ) : zeroTail b r x y 0 :=
  Eventually.of_forall fun _ ↦ eval₂_zero ..

/-- At the endpoint zero the first coordinate alone gives a nonzero relation. -/
theorem endpoint_zero (y : ℝ) : ∃ P, P ≠ 0 ∧ zeroTail 2 X 0 y P :=
  ⟨C X, by simp, Eventually.of_forall fun _ ↦ by simp⟩

/-- At one the first coordinate is again constant. -/
theorem endpoint_one (y : ℝ) : ∃ P, P ≠ 0 ∧ zeroTail 2 X 1 y P :=
  ⟨C (X - C 1), fun h ↦ X_sub_C_ne_zero _ (C_eq_zero.mp h),
    Eventually.of_forall fun _ ↦ by simp⟩

/-- A difference of the same degree as the base has a genuine linear relation. -/
theorem telescoping (x : ℝ) : X - C (X : ℚ[X]) ≠ 0 ∧ zeroTail 2 (X - X ^ 2) x x (X - C X) := by
  refine ⟨X_sub_C_ne_zero _, Eventually.of_forall fun j ↦ ?_⟩
  have he : (X - X ^ 2 : ℚ[X]) = X - X.comp (X ^ 2) := by rw [X_comp]
  rw [trail_coboundary he, eval₂_sub, eval₂_X, eval₂_C]
  simp

/-- Even in this telescoping case, a transcendental offset rules out every relation. -/
theorem shifted {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (z : ℝ) :
    (∃ P, P ≠ 0 ∧ zeroTail 2 (X - X ^ 2) x (x + z) P) ↔ IsAlgebraic ℚ z := by
  have he : (X - X ^ 2 : ℚ[X]) = X - X.comp (X ^ 2) := by rw [X_comp]
  constructor
  · rintro ⟨P, hP, h⟩
    simpa using h.algebraic_sub (by decide) hx hP he
  intro hz
  exact exists_zeroTail_of_algebraic_sub he (by simpa)

/-- Degree divisibility alone misses this obstruction at the fixed point one. -/
theorem powers {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) (m : ℕ) :
    ¬∃ P, P ≠ 0 ∧ zeroTail 2 (X ^ m) x y P := by
  rintro ⟨P, hP, h⟩
  obtain ⟨q, he⟩ := h.coboundary (by decide) hx hP
  have hf := congrArg (aeval (1 : ℝ)) he
  simp [aeval_comp] at hf

end MahlerTailChecks

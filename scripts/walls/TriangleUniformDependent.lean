/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open TDCSG.Walls TriangleFilter TriangleUniform

namespace TriangleUniformDependentTests

/-- A rational line with unequal shifts on opposite sides of the origin. -/
theorem opposite (s : ℂ) : ¬ Function.Injective (address (7 * s) (-5 * s)) := by
  intro h
  exact (by decide : ((5, 7) : Index) ≠ (0, 0))
    (h (by simp [address, zsmul_eq_mul]; ring))

/-- One fixed weight choice works at every scale. -/
theorem growing (s : ℂ) : ∃ (u v w : ℂ) (C : ℝ), 0 < ‖u‖ + ‖v‖ + ‖w‖ ∧
    ∀ N : ℕ, 1 ≤ N → ∃ f : ℂ → ℂ, (Function.support f).Finite ∧
      (∑' z, ‖f z‖) ≤ 5 * (N : ℝ) ^ 3 ∧ ‖f 0‖ = (N : ℝ) ^ 2 ∧
      ∀ z, ‖u * f z + v * f (z + 7 * s) + w * f (z - 5 * s)‖ ≤ C := by
  obtain ⟨u, v, w, C, _, hp, _, h⟩ := signals (opposite s)
  refine ⟨u, v, w, C, hp, ?_⟩
  intro N hn
  obtain ⟨f, ht, _, hm, h0, _, he⟩ := h N hn
  exact ⟨f, ht, hm, h0, by simpa [sub_eq_add_neg] using he⟩

theorem rotated : ¬ ∃ K : ℝ, 0 < K ∧ StrictQuadratic (7 * Complex.I) (-5 * Complex.I) K := by
  rw [strict_quadratic_iff]
  exact opposite _

theorem same (p : ℂ) (K : ℝ) (hk : 0 < K) : ¬ Quadratic p p K := by
  refine dependent ?_ hk
  intro h
  exact (by decide : ((1, 0) : Index) ≠ (0, 1)) (h (by simp [address]))

theorem zero_shift (q : ℂ) (K : ℝ) (hk : 0 < K) : ¬ StrictQuadratic 0 q K := by
  refine dependent_strict ?_ hk
  intro h
  exact (by decide : ((1, 0) : Index) ≠ (0, 0)) (h (by simp [address]))

theorem all_coincide :
    ∃ u v w : ℂ, 0 < ‖u‖ + ‖v‖ + ‖w‖ ∧
      ∀ (f : ℂ → ℂ) z, u * f z + v * f z + w * f z = 0 := by
  obtain ⟨u, v, w, _, hs, h⟩ := coincident (p := 0) (q := 0) (.inl rfl)
  exact ⟨u, v, w, hs, by simpa using h⟩

/-- Collinearity alone still allows the uniform quadratic estimate. -/
theorem irrational : ∃ K : ℝ, 0 < K ∧ Quadratic 1 (Real.sqrt 2) K := by
  rw [quadratic_iff]
  intro i j h
  have he := congrArg Complex.re h
  simp [address, zsmul_eq_mul] at he
  have h₂ : i.2 = j.2 := by
    by_contra hn
    refine irrational_sqrt_two ⟨((j.1 : ℚ) - i.1) / (i.2 - j.2), ?_⟩
    push_cast
    rw [div_eq_iff (sub_ne_zero.mpr (Int.cast_injective.ne hn))]
    linarith
  rw [h₂] at he
  exact Prod.ext (Int.cast_injective (add_right_cancel he)) h₂

/-- Two triples on the real axis with different uniform thresholds. -/
theorem collinear : (∃ K : ℝ, 0 < K ∧ Quadratic 1 (Real.sqrt 2) K) ∧
    ¬ ∃ K : ℝ, 0 < K ∧ StrictQuadratic 1 3 K := by
  refine ⟨irrational, ?_⟩
  rw [strict_quadratic_iff]
  intro h
  exact (by decide : ((3, 0) : Index) ≠ (0, 1)) (h (by norm_num [address, zsmul_eq_mul]))

end TriangleUniformDependentTests

#print axioms TDCSG.Walls.TriangleUniform.coincident
#print axioms TDCSG.Walls.TriangleUniform.signals
#print axioms TDCSG.Walls.TriangleUniform.strict_failure
#print axioms TDCSG.Walls.TriangleUniform.dependent
#print axioms TDCSG.Walls.TriangleUniform.dependent_strict
#print axioms TDCSG.Walls.TriangleUniform.strict_quadratic_iff
#print axioms TDCSG.Walls.TriangleUniform.quadratic_iff
#print axioms TriangleUniformDependentTests.growing
#print axioms TriangleUniformDependentTests.rotated
#print axioms TriangleUniformDependentTests.same
#print axioms TriangleUniformDependentTests.zero_shift
#print axioms TriangleUniformDependentTests.all_coincide
#print axioms TriangleUniformDependentTests.irrational
#print axioms TriangleUniformDependentTests.collinear

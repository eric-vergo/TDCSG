/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformMask
public import TDCSG.Walls.TriangleUniformOrdered

/-!
# The least uniform power for three weighted translations

The constant is independent of the positions, phases and magnitudes.
Restricting to strict triangles leaves the uniform threshold unchanged.
-/

public section

namespace TDCSG.Walls.TriangleUniform

/-- A single cubic constant for all masks with at most three positions. -/
theorem bound : ∃ B : ℝ, 0 < B ∧ ∀ A : Finset ℂ, A.card ≤ 3 →
    ∀ t ∈ A, MaskPower.Control A t 3 B := by
  obtain ⟨K, _, h⟩ := ordered
  exact ⟨max 1 K, zero_lt_one.trans_le (le_max_left ..), fun _ ha _ ht ↦ h.at_most ha ht⟩

/-- Exact uniform threshold over arbitrary complex weights on three sites. -/
theorem power_iff (m : ℕ) : Uniform 3 m ↔ 3 ≤ m := by
  obtain ⟨_, _, h⟩ := ordered
  exact h.power_iff m

/-- Exact threshold when all weights form a strict triangle, with the
constant still chosen before the magnitudes. -/
theorem strict_iff (m : ℕ) : Strict m ↔ 3 ≤ m := by
  obtain ⟨_, _, h⟩ := ordered
  exact h.strict_iff m

/-- Upper bound for three or more taps by iterating the mask reduction. -/
theorem more (n : ℕ) : Uniform (3 + n) (3 * 2 ^ n) := by
  obtain ⟨_, _, h⟩ := ordered
  exact h.more n

/-- Total absolute weight version with one constant for all placements,
including empty masks and zero padding. -/
theorem total : ∃ B : ℝ, 0 < B ∧ ∀ A : Finset ℂ, A.card ≤ 3 →
    ∀ {w f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖MaskPower.mask A w f z‖ ≤ ε) →
      ∀ x : ℂ, (∑ t ∈ A, ‖w t‖) * ‖f x‖ ^ 3 ≤ B * ε * M ^ 2 := by
  obtain ⟨K, hk, h⟩ := bound
  refine ⟨3 * K, by positivity, ?_⟩
  intro A ha w f M ε hf hm he x
  have hε := (norm_nonneg _).trans (he x)
  have hs := Finset.sum_le_sum (s := A) fun t ht ↦ h A ha t ht w f M ε hf hm he x
  rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hs
  change (∑ t ∈ A, ‖w t‖) * ‖f x‖ ^ 3 ≤ (A.card : ℝ) * (K * ε * M ^ 2) at hs
  refine hs.trans ((mul_le_mul_of_nonneg_right (show (A.card : ℝ) ≤ 3 by exact_mod_cast ha)
    (by positivity)).trans_eq ?_)
  ring

end TDCSG.Walls.TriangleUniform

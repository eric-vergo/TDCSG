/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open TDCSG.Walls TriangleUniform

namespace TriangleUniformMaskTests

/-- A non-normalized strict triangle with a nonreal phase. The two smaller
taps act at the same site. -/
theorem ordered_example : ∃ K : ℝ, 0 < K ∧
    ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖4 * f (z - 1) - 3 * f z + 2 * Complex.I * f z‖ ≤ ε) →
      ∀ x, 9 * ‖f x‖ ^ 3 ≤ K * ε * M ^ 2 := by
  obtain ⟨K, hk, h⟩ := ordered
  refine ⟨K, hk, ?_⟩
  intro f M ε hf hm he x
  have ht := h.rescale (a := 1) (b := 0) (d := 0) (u := 4) (v := -3) (w := 2 * Complex.I)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hf hm (ε := ε) (fun z ↦ by simpa [sub_eq_add_neg] using he z) x
  norm_num at ht
  exact ht

/-- The leading tap is in the middle of this unevenly spaced mask. -/
theorem unsorted : ∃ B : ℝ, 0 < B ∧ ∀ {w f : ℂ → ℂ} {M ε : ℝ},
    w 0 = -2 → w 1 = 4 * Complex.I → w 3 = 3 →
    Summable f → (∑' z, ‖f z‖) ≤ M → (∀ z, ‖MaskPower.mask {0, 1, 3} w f z‖ ≤ ε) →
    ∀ x, 9 * ‖f x‖ ^ 3 ≤ B * ε * M ^ 2 := by
  obtain ⟨B, hb, h⟩ := total
  refine ⟨B, hb, ?_⟩
  intro w f M ε h₀ h₁ h₃ hf hm he x
  have hz : (0 : ℂ) ∉ ({1, 3} : Finset ℂ) := by norm_num
  have ht := h {0, 1, 3} (by norm_num [Finset.card_insert_of_notMem hz]) hf hm he x
  rw [Finset.sum_insert hz, Finset.sum_pair (by norm_num : (1 : ℂ) ≠ 3)] at ht
  norm_num [h₀, h₁, h₃] at ht
  exact ht

theorem pair : ∃ B : ℝ, 0 < B ∧ MaskPower.Control {0, 3} 3 3 B := by
  obtain ⟨B, hb, h⟩ := TriangleUniform.bound
  exact ⟨B, hb, h _ (by norm_num) _ (by simp)⟩

theorem full_threshold : Uniform 3 3 ∧ ¬ Uniform 3 2 := by
  simp [power_iff]

theorem strict_threshold : Strict 3 ∧ ¬ Strict 2 := by
  simp [strict_iff]

theorem larger : Uniform 4 6 ∧ ¬ Uniform 4 3 ∧ Uniform 5 12 := by
  refine ⟨more 1, fun h ↦ ?_, more 2⟩
  exact (by decide : ¬ 3 + 1 ≤ 3) (Uniform.lower (n := 3) h)

end TriangleUniformMaskTests

#print axioms TDCSG.Walls.TriangleUniform.Ordered.rescale
#print axioms TDCSG.Walls.TriangleUniform.bound
#print axioms TDCSG.Walls.TriangleUniform.total
#print axioms TDCSG.Walls.TriangleUniform.power_iff
#print axioms TDCSG.Walls.TriangleUniform.strict_iff
#print axioms TDCSG.Walls.TriangleUniform.more
#print axioms TriangleUniformMaskTests.ordered_example
#print axioms TriangleUniformMaskTests.unsorted
#print axioms TriangleUniformMaskTests.pair
#print axioms TriangleUniformMaskTests.full_threshold
#print axioms TriangleUniformMaskTests.strict_threshold
#print axioms TriangleUniformMaskTests.larger

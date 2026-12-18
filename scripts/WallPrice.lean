/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Public checks for length and the order of choices in orbit fragmentation -/

open Set Metric MeasureTheory TDCSG TDCSG.ThinWall
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace WallPriceChecks

/-- The protected origin has a single finite bank cutoff for all radii.
New anchors still support every width above onset, under the same wall. -/
theorem varying_anchor :
    ∃ (D : Set ℂ) (b : ℕ), IsClosed D ∧ IsNowhereDense D ∧ (0 : ℂ) ∉ D ∧
      (∀ k ≥ b, ¬ Bank (⋃ r : ℝ, component 5 r D 0) k) ∧
      (∀ r : ℝ, 0 ≤ r →
        μH[1] (D ∩ closedBall 0 (r + 1)) ≤ ENNReal.ofReal (1800 * (r + 1) ^ 2)) ∧
      ∀ r : ℝ, criticalRadius 5 < r →
        (∀ a ∈ orbit 5 5 r r 0, (⋃ t : ℝ, component 5 t D a).Finite) ∧
        ∀ m : ℕ, 0 < m → ∃ a ∈ orbit 5 5 r r 0 ∩ ball 0 1,
          a ∉ D ∧ Bank (component 5 r D a ∩ ball 0 1) m := by
  obtain ⟨D, hc, hn, hd, hf, hl⟩ := WallPrice.exists_common_wall
    (countable_singleton 0) (finite_singleton 0)
  obtain ⟨b, hb⟩ := bank_cutoff (hf 0 rfl 0 0 (mem_orbit_self ..))
  exact ⟨D, b, hc, hn, disjoint_singleton_right.mp hd, hb, hl, fun r hr ↦
    ⟨hf 0 rfl r, fun _ hm ↦ bank_any hr one_pos hm
      (Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hr.le hr.le 0)) hn⟩⟩

/-- The compact wall can protect both centers and the origin at once.
The path radius can vary up to four, independently of how an anchor was reached. -/
theorem compact_four (x : ℕ → ℂ) :
    ∃ D : Set ℂ, IsCompact D ∧ IsNowhereDense D ∧ Disjoint D {-1, 0, 1} ∧
      μH[1] D ≤ 45000 ∧ ∀ i, ∀ s : ℝ, ∀ a ∈ orbit 5 5 s s (x i),
        (⋃ r ≤ (4 : ℝ), component 5 r D a).Finite := by
  obtain ⟨D, hc, hn, hd, hf, hl⟩ := WallPrice.exists_compact_wall
    (countable_range x) (show ({-1, 0, 1} : Set ℂ).Finite by simp)
    (show (0 : ℝ) ≤ 4 by norm_num)
  refine ⟨D, hc, hn, hd, ?_, fun i ↦ hf _ (mem_range_self i)⟩
  norm_num at hl
  exact hl

/-- There is no universal choice for all seeds, even if the length restriction
is lifted and only the single radius just chosen is tested. -/
theorem missed_orbit {D : Set ℂ} (hD : IsNowhereDense D) {r : ℝ} (hr : criticalRadius 5 < r) :
    ∃ x ∈ ball (0 : ℂ) 1, component 5 r D x = orbit 5 5 r r x ∧
      (component 5 r D x).Infinite := by
  obtain ⟨x, hx, he, hi, -⟩ := exists_uncut hD.isMeagre hr one_pos
  exact ⟨x, hx, he, he.symm ▸ hi⟩

#print axioms WallPrice.finite_first_hits
#print axioms WallPrice.near_lines
#print axioms WallPrice.lines_nowhereDense
#print axioms WallPrice.length_le
#print axioms WallPrice.exists_wall_at_anchors
#print axioms WallPrice.exists_common_wall
#print axioms WallPrice.component_truncate
#print axioms WallPrice.finite_truncate
#print axioms WallPrice.exists_compact_wall
#print axioms varying_anchor
#print axioms compact_four
#print axioms missed_orbit

end WallPriceChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCube
public import TDCSG.Family.WordCoverLimit
import TDCSG.Family.IsolationSpectrum

/-!
# A lower bound on the word count for thin split cubes

Among `M + 1` equally spaced points along a long edge, a single word translating by the
displacement works at two points. Its validity at their midpoint persists at a smaller
radius. If the displacement can be arbitrarily small and nonzero, isolation radii
accumulate from above at this smaller radius, which must therefore be at least critical.
-/

public section

open TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Family

variable {n M : ℕ} {r L : ℝ}

/-- Arbitrarily small nonzero valid translations force the radius to be at least critical.
The words and the seeds may both depend on the tolerance. -/
theorem criticalRadius_le_of_small_translation_words (hn : (infiniteRadii n).Nonempty)
    (hr : 0 ≤ r) (h : ∀ η : ℝ, 0 < η → ∃ (w : List Letter) (p d : ℂ),
      d ≠ 0 ∧ ‖d‖ < η ∧ WordValid n r w p p ∧ ∀ z, globalWord n w z = z + d) :
    criticalRadius n ≤ r := by
  apply (isolatedRadii_accumulate_right_iff_criticalRadius_le hn).mp
  intro a ha
  obtain ⟨w, p, d, hd, hdlt, hw, ht⟩ := h (a - r) (sub_pos.mpr ha)
  obtain ⟨s, hrs, hs, q, hq⟩ :=
    exists_finitelyIsolated_of_translation (order_ne_zero_of_nonempty hn) hr hd hw ht
  exact ⟨s, ⟨hr.trans_lt hrs, q, hq⟩, hrs, hs.trans_lt (by linarith)⟩

/-- With at most `M` words, arbitrarily short nonzero translations can cover segments
of length at least `L` only if the squared radius exceeds the squared critical radius by
at least `(L / M) ^ 2 / 4`. -/
theorem le_mul_sqrt_of_small_segment_translations (hn : (infiniteRadii n).Nonempty)
    (hL : 0 < L) (h : ∀ η : ℝ, 0 < η → ∃ p v d : ℂ, L ≤ ‖v‖ ∧ d ≠ 0 ∧ ‖d‖ < η ∧
      HasWordCover n r M (segment ℝ p (p + v)) d) :
    L ≤ 2 * (M : ℝ) * √(r ^ 2 - criticalRadius n ^ 2) := by
  have hM : 0 < (M : ℝ) := by
    obtain ⟨p, v, d, -, -, -, hc⟩ := h 1 zero_lt_one
    exact Nat.cast_pos.mpr (hc.card_pos ⟨p, left_mem_segment ℝ _ _⟩)
  have hmid : criticalRadius n ≤ √(r ^ 2 - (L / M) ^ 2 / 4) := by
    apply criticalRadius_le_of_small_translation_words hn (Real.sqrt_nonneg _)
    intro η hη
    obtain ⟨p, v, d, hv, hd, hlt, hc⟩ := h η hη
    obtain ⟨w, x, y, -, -, hxy, ht, hx, hy⟩ := hc.exists_valid_word_dist_ge_div
    have hsep := (div_le_div_of_nonneg_right hv hM.le).trans hxy
    refine ⟨w, (x + y) / 2, d, hd, hlt, (wordValid_midpoint hx hy).mono ?_, ht⟩
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hL.le hM.le) hsep 2) (by norm_num)) _
  have hR : 0 < criticalRadius n := zero_lt_one.trans_le (one_le_criticalRadius hn)
  have hsq := le_of_not_gt (mt (Real.sqrt_lt' hR).mpr hmid.not_gt)
  have hle : L / M / 2 ≤ √(r ^ 2 - criticalRadius n ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [hsq])
  have hbound := (div_le_iff₀ hM).mp ((div_le_iff₀ zero_lt_two).mp hle)
  linarith only [hbound]

/-- The number of words required for a family of split cubes with a long side and
arbitrarily small displacement grows at least inversely with the square root of the
gap in squared radii. -/
theorem le_mul_sqrt_of_thin_splitCube (hn : (infiniteRadii n).Nonempty) (hL : 0 < L)
    (h : ∀ η : ℝ, 0 < η → ∃ a v w d : ℂ, L ≤ ‖v‖ ∧ ‖d‖ < η ∧ SplitCube n r M a v w d) :
    L ≤ 2 * (M : ℝ) * √(r ^ 2 - criticalRadius n ^ 2) := by
  apply le_mul_sqrt_of_small_segment_translations hn hL
  intro η hη
  obtain ⟨a, v, w, d, hv, hlt, hc⟩ := h η hη
  obtain ⟨W, hW, hcover⟩ := hc.face_d
  exact ⟨a, v, d, hv, hc.displacement_ne_zero, hlt, W, hW,
    fun x hx ↦ hcover x (segment_subset_cubeFace a v w hx)⟩

/-- At the critical radius a fixed word bound and a positive lower bound on the first side
give a uniform positive lower bound on the displacement. -/
theorem exists_pos_le_norm_displacement_of_splitCube_criticalRadius
    (hn : (infiniteRadii n).Nonempty) (hL : 0 < L) (M : ℕ) :
    ∃ η > 0, ∀ a v w d : ℂ, L ≤ ‖v‖ → SplitCube n (criticalRadius n) M a v w d → η ≤ ‖d‖ := by
  by_contra! h
  have hle := le_mul_sqrt_of_thin_splitCube (M := M) (r := criticalRadius n) hn hL (by
    intro η hη
    obtain ⟨a, v, w, d, hv, hc, hlt⟩ := h η hη
    exact ⟨a, v, w, d, hv, hlt, hc⟩)
  exact hL.not_ge (by simpa using hle)

end TDCSG.Family

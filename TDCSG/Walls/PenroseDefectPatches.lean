/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PenroseDefect
public import TDCSG.Walls.PentagridTiling

/-!
# Agreement away from the Penrose defect lines

Arbitrarily large disks on the positive real ray miss the lines, even after
enlarging the disk for the corner tests. At the observer, a single vertex
distinguishes the two parities.
-/

@[expose] public section

open Complex Filter Metric
open scoped ComplexConjugate goldenRatio symmDiff

namespace TDCSG.Five.Label

private theorem abs_dir_re_lower (j : Fin 5) : (φ - 1) / 2 ≤ |(dir j).re| := by
  have h1 : (dir 1).re = (φ - 1) / 2 := by simpa [dir] using re_zeta
  have h := Real.one_lt_goldenRatio
  fin_cases j
  · change (φ - 1) / 2 ≤ |(dir 0).re|
    simp [dir_zero]
    linarith [Real.goldenRatio_lt_two]
  · change (φ - 1) / 2 ≤ |(dir 1).re|
    rw [h1, abs_of_nonneg (by linarith)]
  · change (φ - 1) / 2 ≤ |(zeta ^ 2).re|
    rw [re_zeta_sq, abs_of_nonpos (by linarith)]
    linarith
  · change (φ - 1) / 2 ≤ |(zeta ^ 3).re|
    rw [re_zeta_pow_three, abs_of_nonpos (by linarith)]
    linarith
  · change (φ - 1) / 2 ≤ |(zeta ^ 4).re|
    rw [re_zeta_pow_four, abs_of_nonneg (by linarith)]

private theorem abs_re_le_half_of_mem_line {l : Fin 4} {j : Fin 5} {z : ℂ}
    (h : z ∈ penroseDefectLine l j) : |(z * conj (dir j)).re| ≤ 1 / 2 := by
  have hp : |ψ| ≤ 1 := by
    rw [← Real.one_sub_goldenConj]
    exact abs_le.mpr ⟨by linarith [Real.goldenRatio_lt_two],
      by linarith [Real.one_lt_goldenRatio]⟩
  have hc : |conjugateScale l| ≤ 1 := by
    fin_cases l <;> simp [conjugateScale, hp]
  change 2 * (z * conj (dir j)).re = -ψ * conjugateScale l at h
  have he := congrArg abs h
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg] at he
  have hh := mul_le_mul hp hc (abs_nonneg _) (by norm_num)
  linarith

private theorem not_mem_defectLine_of_mem_closedBall {R t : ℝ} (ht : 0 ≤ t)
    (h : R + 1 / 2 < t * ((φ - 1) / 2)) {l : Fin 4} {j : Fin 5} {z : ℂ}
    (hz : z ∈ closedBall (t : ℂ) R) : z ∉ penroseDefectLine l j := by
  intro hl
  have hline := abs_re_le_half_of_mem_line hl
  have hb : |((z - (t : ℂ)) * conj (dir j)).re| ≤ R :=
    (abs_re_le_norm _).trans (by simpa [norm_mul, norm_dir, dist_eq_norm] using hz)
  have he : ((z - (t : ℂ)) * conj (dir j)).re = (z * conj (dir j)).re - t * (dir j).re := by
    rw [sub_mul, sub_re, mul_re (t : ℂ), ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re]
  rw [he, abs_sub_comm] at hb
  have ha : |t * (dir j).re| ≤ R + 1 / 2 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hb).1, (abs_le.mp hline).1],
      by linarith [(abs_le.mp hb).2, (abs_le.mp hline).2]⟩
  rw [abs_mul, abs_of_nonneg ht] at ha
  exact h.not_ge ((mul_le_mul_of_nonneg_left (abs_dir_re_lower j) ht).trans ha)

/-- The two parity limits give identical vertex patches in any ball on the
positive real ray satisfying the displayed distance bound. -/
theorem penroseSide_eq_on_real_closedBall (k m : ℕ) {R t : ℝ} (ht : 0 ≤ t)
    (h : R + 1 / 2 < t * ((φ - 1) / 2)) :
    penroseSide k ∩ closedBall (t : ℂ) R = penroseSide m ∩ closedBall (t : ℂ) R := by
  ext z
  rw [Set.mem_inter_iff, Set.mem_inter_iff]
  refine and_congr_left fun hz ↦ ?_
  suffices hd : z ∉ penroseSide k ∆ penroseSide m by
    simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hd
    exact ⟨hd.1, hd.2⟩
  intro hd
  obtain ⟨l, h₁⟩ := Set.mem_iUnion.mp (penroseSide_symmDiff_subset_lines k m hd)
  obtain ⟨j, h₂⟩ := Set.mem_iUnion.mp h₁
  exact not_mem_defectLine_of_mem_closedBall ht h hz h₂

private theorem rhombTiles_meeting_eq_of_eq_on {S U : Set ℂ} {x : ℂ} {R : ℝ}
    (he : S ∩ closedBall x (R + 4) = U ∩ closedBall x (R + 4)) :
    {T ∈ rhombTiles S | (T ∩ closedBall x R).Nonempty} =
      {T ∈ rhombTiles U | (T ∩ closedBall x R).Nonempty} := by
  have hm {A B : Set ℂ} (h : A ∩ closedBall x (R + 4) = B ∩ closedBall x (R + 4)) :
      {T ∈ rhombTiles A | (T ∩ closedBall x R).Nonempty} ⊆
        {T ∈ rhombTiles B | (T ∩ closedBall x R).Nonempty} := by
    rintro _ ⟨⟨z, i, j, hij, hs, rfl⟩, hy⟩
    obtain ⟨y, hy, hr⟩ := hy
    refine ⟨⟨z, i, j, hij, fun w hw ↦ ?_, rfl⟩, y, hy, hr⟩
    have hz := mem_closedBall.mp (gridRhomb_subset_closedBall z i j hy)
    have hw' := mem_closedBall.mp (gridRhomb_subset_closedBall z i j
      (subset_convexHull ℝ _ hw))
    exact ((Set.ext_iff.mp h w).mp ⟨hs hw, mem_closedBall.mpr (by
      linarith [mem_closedBall.mp hr, dist_triangle w z y, dist_triangle w y x,
        dist_comm y z])⟩).1
  exact Set.Subset.antisymm (hm he) (hm he.symm)

/-- At every scale the two recovered tilings have a common translated patch,
including all tiles that cross the observation boundary. -/
theorem exists_penroseSide_common_closedBall (k m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t : ℝ, 0 < t ∧
      penroseSide k ∩ closedBall (t : ℂ) R = penroseSide m ∩ closedBall (t : ℂ) R ∧
      {T ∈ rhombTiles (penroseSide k) | (T ∩ closedBall (t : ℂ) R).Nonempty} =
        {T ∈ rhombTiles (penroseSide m) | (T ∩ closedBall (t : ℂ) R).Nonempty} := by
  have hφ : 0 < (φ - 1) / 2 := by linarith [Real.one_lt_goldenRatio]
  let t := (R + 5) / ((φ - 1) / 2)
  have ht : 0 < t := div_pos (by positivity) hφ
  have he : t * ((φ - 1) / 2) = R + 5 := div_mul_cancel₀ _ hφ.ne'
  refine ⟨t, ht, penroseSide_eq_on_real_closedBall k m ht.le (by rw [he]; linarith), ?_⟩
  apply rhombTiles_meeting_eq_of_eq_on
  exact penroseSide_eq_on_real_closedBall k m ht.le (by rw [he]; linarith)

/-- A membership test at one reads the parity of the one-sided limit. -/
theorem one_mem_penroseSide_iff (k : ℕ) : (1 : ℂ) ∈ penroseSide k ↔ Odd k := by
  rcases Nat.even_or_odd k with hk | hk
  · have he : penroseSide k = penroseSide 0 := by simp [penroseSide, hk.neg_one_pow]
    simp [he, one_mem_penroseSide_odd_sdiff_even.2, Nat.not_odd_iff_even.mpr hk]
  · have he : penroseSide k = penroseSide 1 := by simp [penroseSide, hk.neg_one_pow]
    simp [he, hk, one_mem_penroseSide_odd_sdiff_even.1]

end TDCSG.Five.Label

namespace TDCSG.Exterior

open TDCSG.Five.Label

/-- Eventually the membership test at one reads the stage parity directly
from the four observations at observer nine, for every positive disk radius. -/
theorem eventually_one_mem_observerPenrose_iff :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r →
      ((1 : ℂ) ∈ observerPenrose r k ↔ Odd k) := by
  filter_upwards [eventually_observerPenrose_eq_side 1] with k hk r hr
  have ho : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall, dist_eq_norm]
  simpa only [Set.mem_inter_iff, ho, and_true, one_mem_penroseSide_iff]
    using Set.ext_iff.mp (hk r hr) 1

end TDCSG.Exterior

end

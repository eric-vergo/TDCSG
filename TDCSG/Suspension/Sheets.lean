/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.ItineraryValidity
import TDCSG.CriticalRadius.Five
import TDCSG.Family.FiveFrameReturn
import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Five disjoint rotated sections in the right disk

Two rotated supporting lines meet in exactly one point. For adjacent labels one
of the coordinates is the omitted right endpoint. At separation two, one
coordinate is the golden ratio and lies beyond the chord.
-/

@[expose] public section

open Metric Set
open scoped goldenRatio Real

namespace TDCSG.Suspension

open Five Five.Cyc Family CriticalRadius
local notation "ζ" => Five.zeta
local notation "E" => embed pointE

/-- Sheet `j` is the image of the fivefold chord under `j` inverse right turns. -/
noncomputable def sheet (j : Fin 5) (t : ℝ) : ℂ :=
  1 + ζ ^ j.val * (fiveChord.point t - 1)

private theorem pointE_eq : E = ζ - ζ ^ 2 := by simp [embed, pointE, sub_eq_add_neg]

private theorem unique_intersection {u : ℂ} (hu : u.im ≠ 0) {t s a b : ℝ}
    (h : fiveChord.point t - 1 = u * (fiveChord.point s - 1))
    (h₀ : (a : ℂ) * E - 1 = u * ((b : ℂ) * E - 1)) : t = a ∧ s = b := by
  change t • E - 1 = u * (s • E - 1) at h
  simp only [Complex.real_smul] at h
  have he : (t : ℂ) - a = u * ((s : ℂ) - b) := by
    apply mul_right_cancel₀ embed_pointE_ne_zero
    linear_combination h - h₀
  have hi := congrArg Complex.im he
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.sub_re,
    Complex.ofReal_re, sub_self, mul_zero, zero_add] at hi
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hu)
  rw [hs, sub_self, mul_zero] at he
  exact ⟨Complex.ofReal_injective (sub_eq_zero.mp he), hs⟩

/-- The intersection at separation one uses the missing endpoint. -/
theorem adjacent_intersection {t s : ℝ}
    (h : fiveChord.point t - 1 = ζ * (fiveChord.point s - 1)) :
    t = φ - 1 ∧ s = 1 := by
  apply unique_intersection five_zeta_im_ne_zero h
  rw [pointE_eq, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one,
    ← zeta_add_zeta_pow_four]
  linear_combination (1 - ζ) * zeta_pow_five

/-- The intersection at separation two is outside the second chord. -/
theorem diagonal_intersection {t s : ℝ}
    (h : fiveChord.point t - 1 = ζ ^ 2 * (fiveChord.point s - 1)) :
    t = 0 ∧ s = φ := by
  have hi : (ζ ^ 2).im ≠ 0 := by
    intro hz
    have he := Complex.conj_eq_iff_im.mpr hz
    rw [conj_zeta_sq] at he
    exact (by decide : (3 : ℕ) ≠ 2)
      (isPrimitiveRoot_zeta.pow_inj (by decide) (by decide) he)
  apply unique_intersection hi h
  rw [pointE_eq, Complex.ofReal_zero, show (φ : ℂ) = -(ζ ^ 2 + ζ ^ 3) by
    rw [zeta_sq_add_zeta_cube, neg_neg]]
  linear_combination (1 - ζ ^ 2) * zeta_pow_five

private theorem no_intersection {t s : ℝ} {j k : Fin 5} (hs : s < 1)
    (h : sheet j t = sheet k s) (hd : (k.val + 5 - j.val) % 5 ∈ Icc 1 2) : False := by
  have he : fiveChord.point t - 1 =
      ζ ^ ((k.val + 5 - j.val) % 5) * (fiveChord.point s - 1) := by
    apply mul_left_cancel₀ (pow_ne_zero j.val (isPrimitiveRoot_zeta.ne_zero (by decide)))
    rw [zeta_pow_mod, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega),
      pow_add, zeta_pow_five, mul_one]
    exact add_left_cancel h
  rcases show (k.val + 5 - j.val) % 5 = 1 ∨ (k.val + 5 - j.val) % 5 = 2
      from by obtain ⟨_, _⟩ := hd; omega with h₁ | h₂
  · rw [h₁, pow_one] at he
    exact hs.ne (adjacent_intersection he).2
  · rw [h₂] at he
    exact hs.not_ge ((diagonal_intersection he).2.symm ▸ Real.one_lt_goldenRatio.le)

/-- The planar point recovers both the sheet label and the chord coordinate. -/
theorem sheet_injective {j k : Fin 5} {t s : ℝ} (ht : t ∈ Ico (-1) 1) (hs : s ∈ Ico (-1) 1)
    (h : sheet j t = sheet k s) : j = k ∧ t = s := by
  by_cases he : j = k
  · subst k
    have hh := mul_left_cancel₀ (pow_ne_zero j.val (isPrimitiveRoot_zeta.ne_zero (by decide)))
      (add_left_cancel h)
    exact ⟨rfl, smul_left_injective ℝ embed_pointE_ne_zero (sub_left_inj.mp hh)⟩
  by_cases hd : (k.val + 5 - j.val) % 5 ∈ Icc 1 2
  · exact (no_intersection hs.2 h hd).elim
  · exact (no_intersection ht.2 h.symm (by simp only [mem_Icc] at hd ⊢; omega)).elim

theorem sheet_dist (j : Fin 5) (t : ℝ) :
    dist (sheet j t) 1 = dist (fiveChord.point t) 1 := by
  simp [sheet, dist_eq_norm, norm_pow, norm_zeta]

private theorem right_endpoints :
    -E ∈ closedBall (1 : ℂ) (criticalRadius 5) ∧ E ∈ closedBall (1 : ℂ) (criticalRadius 5) := by
  constructor
  · rw [mem_closedBall, dist_eq_norm, ← neg_add', norm_neg, criticalRadius_five,
      ← norm_embed_pointE_add_one_sq, Real.sqrt_sq (norm_nonneg _)]
  · have h := mem_closedBall_of_memCheckAt (α := 3) (β := 1) (c := right) (v := pointE)
      (by decide) (r := criticalRadius 5) (by rw [criticalRadius_five]; simp)
    simpa [right, embed] using h

theorem sheet_mem (j : Fin 5) {t : ℝ} (ht : t ∈ Ico (-1) 1) :
    sheet j t ∈ closedBall 1 (criticalRadius 5) := by
  rw [mem_closedBall, sheet_dist, ← mem_closedBall]
  apply (convex_closedBall _ _).segment_subset right_endpoints.1 right_endpoints.2
  have h := mem_image_of_mem (LinearMap.toSpanSingleton ℝ ℂ E).toAffineMap
    (show t ∈ Icc (-1) 1 from ⟨ht.1, ht.2.le⟩)
  rw [← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1), image_segment] at h
  simpa [Chord.point, fiveChord] using h

theorem sheet_mem_ball (j : Fin 5) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    sheet j t ∈ ball 1 (criticalRadius 5) := by
  rw [mem_ball, sheet_dist, ← mem_ball, ← interior_closedBall']
  apply (strictConvex_closedBall ℝ _ _).openSegment_subset right_endpoints.1 right_endpoints.2
    (neg_ne_self.mpr embed_pointE_ne_zero)
  have h := mem_image_of_mem (LinearMap.toSpanSingleton ℝ ℂ E).toAffineMap ht
  rw [← openSegment_eq_Ioo (by norm_num : (-1 : ℝ) < 1), image_openSegment] at h
  simpa [Chord.point, fiveChord] using h

end TDCSG.Suspension
end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ShiftLines
public import TDCSG.Family.FrameAngle
import TDCSG.CriticalRadius.StrictThickening
import TDCSG.Family.SegmentCrossing
import TDCSG.Family.SegmentLine

/-!
# Crossing angles in minimal strict sets

In a line-covered minimal strict set at a transcendental critical radius, all
nonparallel segment crossings have the same unoriented angle. No three pairwise
nonparallel segments can meet. The normalized squared determinant is four times
the squared sine of the angle, independent of the lengths or orientations of the arms.
-/

public section

open Complex Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {K : Set ℂ} {x y z u v w : ℂ}

private theorem determinant_sq_of_parallel {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hu : (u / A).im = 0) (hv : (v / B).im = 0) :
    determinant u v ^ 2 = 4 * (1 - (A / B).re ^ 2) * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  have hreal {a b : ℂ} (hb : ‖b‖ = 1) (h : (a / b).im = 0) :
      ((a / b).re : ℂ) * b = a := by
    have he : ((a / b).re : ℂ) = a / b := by simpa [h] using re_add_im (a / b)
    rw [he, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero))]
  have hi := sq_norm_sub_sq_re (A / B)
  rw [norm_div, hA, hB, div_one, one_pow] at hi
  rw [hi, ← hreal hA hu, ← hreal hB hv, div_eq_mul_inv A B, inv_eq_conj hB]
  simp only [norm_mul, hA, hB, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    determinant, mul_im, mul_re, conj_im, conj_re, ofReal_re, ofReal_im]
  ring

private theorem frame_angle_of_nonparallel {α β V : ℂ}
    (hn : n ≠ 0) (hV : ‖V‖ = 1) (hα : α ^ n = 1) (hβ : β ^ n = 1)
    (hu : (u / (α * V)).im = 0) (hv : (v / (β * V)).im = 0)
    (hne : determinant u v ≠ 0) :
    α ≠ β ∧ determinant u v ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) = 4 * (1 - (α / β).re ^ 2) := by
  have hαn := norm_eq_one_of_pow_eq_one hα hn
  have hβn := norm_eq_one_of_pow_eq_one hβ hn
  have he := determinant_sq_of_parallel
    (by rw [norm_mul, hαn, hV, one_mul]) (by rw [norm_mul, hβn, hV, one_mul]) hu hv
  rw [mul_div_mul_right _ _ (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero))] at he
  have hprod := he ▸ pow_ne_zero 2 hne
  refine ⟨?_, (div_eq_iff (right_ne_zero_of_mul hprod)).mpr he⟩
  rintro rfl
  simp [div_self (norm_ne_zero_iff.mp (hαn.trans_ne one_ne_zero))] at hprod

namespace IsMinimalStrictSet

variable (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)

include hK hline

/-- Crossings with unequal normalized squared determinants in one line-covered
minimal strict set force algebraicity of the critical radius. -/
theorem isAlgebraic_criticalRadius_of_distinct_crossing_angles
    (hx : segment ℝ z x ⊆ K) (hy : segment ℝ z y ⊆ K) (hxy : determinant (x - z) (y - z) ≠ 0)
    (hu : segment ℝ w u ⊆ K) (hv : segment ℝ w v ⊆ K) (huv : determinant (u - w) (v - w) ≠ 0)
    (hne : determinant (x - z) (y - z) ^ 2 / (‖x - z‖ ^ 2 * ‖y - z‖ ^ 2) ≠
      determinant (u - w) (v - w) ^ 2 / (‖u - w‖ ^ 2 * ‖v - w‖ ^ 2)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hn := hK.order_ne_zero
  obtain ⟨p, hp, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  have hinf := hK.infinite p hp
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hinf hbase
  have hsub := hK.subset_closure_orbit hp
  obtain ⟨α, hα, ha, hax⟩ := exists_frame_direction_of_segment hn hδ hdir (hx.trans hsub)
  obtain ⟨β, hβ, hb, hby⟩ := exists_frame_direction_of_segment hn hδ hdir (hy.trans hsub)
  obtain ⟨γ, hγ, hc, hcu⟩ := exists_frame_direction_of_segment hn hδ hdir (hu.trans hsub)
  obtain ⟨η, hη, hd, hdv⟩ := exists_frame_direction_of_segment hn hδ hdir (hv.trans hsub)
  obtain ⟨hab, h₁⟩ := frame_angle_of_nonparallel hn hV hα hβ hax hby hxy
  obtain ⟨hcd, h₂⟩ := frame_angle_of_nonparallel hn hV hγ hη hcu hdv huv
  apply isAlgebraic_criticalRadius_of_frame_overlaps_of_re_div_ne hinf hbase ha hb hab hc hd hcd
  exact fun h ↦ hne (by rw [h₁, h₂, h])

/-- Three pairwise nonparallel segments meeting at a point of a line-covered minimal
strict set force algebraicity, including when all three crossing angles agree. -/
theorem isAlgebraic_criticalRadius_of_three_nonparallel_segments
    (hx : segment ℝ z x ⊆ K) (hy : segment ℝ z y ⊆ K) (hw : segment ℝ z w ⊆ K)
    (hxy : determinant (x - z) (y - z) ≠ 0) (hxw : determinant (x - z) (w - z) ≠ 0)
    (hyw : determinant (y - z) (w - z) ≠ 0) : IsAlgebraic ℚ (criticalRadius n) := by
  have hn := hK.order_ne_zero
  obtain ⟨p, hp, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  have hinf := hK.infinite p hp
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hinf hbase
  have hsub := hK.subset_closure_orbit hp
  obtain ⟨α, hα, ha, hax⟩ := exists_frame_direction_of_segment hn hδ hdir (hx.trans hsub)
  obtain ⟨β, hβ, hb, hby⟩ := exists_frame_direction_of_segment hn hδ hdir (hy.trans hsub)
  obtain ⟨γ, hγ, hc, hcw⟩ := exists_frame_direction_of_segment hn hδ hdir (hw.trans hsub)
  exact isAlgebraic_criticalRadius_of_triple_frame_overlap hinf hbase ha hb
    (frame_angle_of_nonparallel hn hV hα hβ hax hby hxy).1 hc
    (frame_angle_of_nonparallel hn hV hα hγ hax hcw hxw).1
    (frame_angle_of_nonparallel hn hV hβ hγ hby hcw hyw).1

end IsMinimalStrictSet

end TDCSG.CriticalRadius

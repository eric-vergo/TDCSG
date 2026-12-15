/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PatchFrequencyUniform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Area ratios from averaged crop counts
-/

public section

open Filter Metric Set MeasureTheory
open TDCSG.Five TDCSG.Five.Label
open scoped Pointwise

namespace TDCSG.Walls.PatchFrequency

variable {W U : Set ℂ} {x z : ℂ} {H : ℝ}

private noncomputable def overlap (W U : Set ℂ) (a : Label) : Set ℂ :=
  U ∩ (fun p : ℂ ↦ 2 * proj a - p) ⁻¹' W

private theorem isCompact_overlap (hW : IsCompact W) (hU : IsCompact U) (a : Label) :
    IsCompact (overlap W U a) :=
  hU.of_isClosed_subset
    (hU.isClosed.inter (hW.isClosed.preimage (continuous_const.sub continuous_id)))
    inter_subset_left

private theorem count_indicator (hW : IsCompact W) (hU : IsCompact U) :
    U.indicator (fun p ↦ count W (-p) z H) =
      fun p ↦ ∑ a ∈ (labels_finite (x := 0) (hW.add hU).isBounded
        (isCompact_closedBall z H).isBounded).toFinset,
        (overlap W U a).indicator (fun _ ↦ (1 : ℝ)) p := by
  classical
  let V := closedBall z H
  let F := (labels_finite (x := 0) (hW.add hU).isBounded
    (isCompact_closedBall z H).isBounded).toFinset
  funext p
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp]
    have hfin := labels_finite (x := -p) hW.isBounded (isCompact_closedBall z H).isBounded
    have he : hfin.toFinset = F.filter fun a ↦ p ∈ overlap W U a := by
      ext a
      simp only [F, Set.Finite.mem_toFinset, Finset.mem_filter]
      change (_ ∧ -p + 2 * proj a ∈ W ∧ _) ↔ (_ ∧ p ∈ overlap W U a)
      constructor
      · rintro ⟨hw, ha, hc⟩
        have ha' : 2 * proj a - p ∈ W := by simpa [sub_eq_add_neg, add_comm] using ha
        exact ⟨⟨hw, ⟨_, ha', p, hp, by simp⟩, hc⟩, hp, ha'⟩
      · rintro ⟨⟨hw, -, hc⟩, -, ha⟩
        exact ⟨hw, by simpa [sub_eq_add_neg, add_comm] using ha, hc⟩
    change count W (-p) z H = ∑ a ∈ F, _
    rw [count, ncard_eq_toFinset_card _ hfin, he]
    rw [← mul_one ((F.filter fun a ↦ p ∈ overlap W U a).card : ℝ),
      ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    simp only [indicator_apply]
  · rw [indicator_of_notMem hp]
    simp [overlap, hp]

private theorem integrableOn_count (hW : IsCompact W) (hU : IsCompact U) :
    IntegrableOn (fun p ↦ count W (-p) z H) U := by
  rw [← integrable_indicator_iff hU.isClosed.measurableSet, count_indicator hW hU]
  apply integrable_finsetSum
  intro a _
  have h := isCompact_overlap hW hU a
  rw [integrable_indicator_iff h.isClosed.measurableSet]
  exact integrableOn_const h.measure_lt_top.ne

private theorem overlap_area_comm (hW : IsCompact W) (hU : IsCompact U) (a : Label) :
    volume.real (overlap W U a) = volume.real (overlap U W a) := by
  let f (p : ℂ) := 2 * proj a - p
  have he : f ⁻¹' overlap U W a = overlap W U a := by
    ext p
    simp [f, overlap, sub_sub_cancel, and_comm]
  have hm : MeasurePreserving f volume volume := volume.measurePreserving_sub_left _
  exact congrArg ENNReal.toReal (he ▸ hm.measure_preimage
    (isCompact_overlap hU hW a).isClosed.measurableSet.nullMeasurableSet)

private theorem mixed_integrals_eq (hW : IsCompact W) (hU : IsCompact U) :
    (∫ p in U, count W (-p) z H) = ∫ p in W, count U (-p) z H := by
  simp_rw [← integral_indicator hU.isClosed.measurableSet,
    ← integral_indicator hW.isClosed.measurableSet,
    count_indicator hW hU, count_indicator hU hW]
  have he (B C : Set ℂ) (hB : IsCompact B) (hC : IsCompact C) (a : Label) :
      Integrable ((overlap B C a).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff (isCompact_overlap hB hC a).isClosed.measurableSet).mpr
      (integrableOn_const (isCompact_overlap hB hC a).measure_lt_top.ne)
  rw [integral_finsetSum _ (fun a _ ↦ he W U hW hU a),
    integral_finsetSum _ (fun a _ ↦ he U W hU hW a)]
  have hi (B C : Set ℂ) (hB : IsCompact B) (hC : IsCompact C) (a : Label) :
      (∫ p, (overlap B C a).indicator (fun _ ↦ (1 : ℝ)) p) = volume.real (overlap B C a) :=
    integral_indicator_one (isCompact_overlap hB hC a).isClosed.measurableSet
  simp_rw [hi W U hW hU, hi U W hU hW]
  have hf : (labels_finite (x := 0) (hW.add hU).isBounded
      (isCompact_closedBall z H).isBounded).toFinset =
      (labels_finite (x := 0) (hU.add hW).isBounded
        (isCompact_closedBall z H).isBounded).toFinset := by
    ext a
    simp [add_comm W U]
  rw [hf]
  exact Finset.sum_congr rfl fun a _ ↦ overlap_area_comm hW hU a

private theorem averaging_error (hW : IsCompact W) (hU : IsCompact U) {e : ℝ}
    (he : ∀ p : ℂ, |count W (-p) z H - count W x z H| ≤ e) :
    |(∫ p in U, count W (-p) z H) - count W x z H * volume.real U| ≤ e * volume.real U := by
  let μ := (volume : Measure ℂ).restrict U
  let : IsFiniteMeasure μ := ⟨by simp [μ, hU.measure_lt_top]⟩
  have hi : Integrable (fun p ↦ count W (-p) z H) μ := integrableOn_count hW hU
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ fun p ↦
    (show ‖count W (-p) z H - count W x z H‖ ≤ e by simpa [Real.norm_eq_abs] using he p))
  rw [integral_sub hi (integrable_const _), integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_comm (volume.real U), Real.norm_eq_abs] at h
  exact h

private theorem interior_nonempty_of_volume (hU : IsCompact U) (hn : volume (frontier U) = 0)
    (hp : 0 < volume.real U) : (interior U).Nonempty := by
  by_contra! he
  have he' : U = frontier U := by
    simpa [hU.isClosed.closure_eq, he] using closure_eq_interior_union_frontier (s := U)
  simp [Measure.real, show volume U = 0 from he' ▸ hn] at hp

/-- The ratio of crop counts tends uniformly to the ratio of window areas.
Both the physical chart shift and the internal crop centre are arbitrary. -/
theorem uniform_count_ratio (hW : IsCompact W) (hnW : volume (frontier W) = 0)
    (hU : IsCompact U) (hnU : volume (frontier U) = 0) (hpos : 0 < volume.real U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x z : ℂ,
      |count W x z H / count U x z H - volume.real W / volume.real U| < ε := by
  obtain ⟨c, hc, hlow⟩ := count_lower hU.isBounded (interior_nonempty_of_volume hU hnU hpos)
  let M := volume.real U + volume.real W
  have hM : 0 < M := add_pos_of_pos_of_nonneg hpos measureReal_nonneg
  let e := ε * c * volume.real U / (2 * M)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [uniform_count_comparison hW hnW he, uniform_count_comparison hU hnU he,
    hlow, eventually_gt_atTop (0 : ℝ)] with H hw hu hl hH x z
  have h₁ := averaging_error (x := x) hW hU (fun p ↦ (hw (-p) x z z).le)
  have h₂ := averaging_error (x := x) hU hW (fun p ↦ (hu (-p) x z z).le)
  rw [mixed_integrals_eq hW hU] at h₁
  have h₁' : |count W x z H * volume.real U - (∫ p in W, count U (-p) z H)| ≤
      e * H ^ 2 * volume.real U := (abs_sub_comm _ _).trans_le h₁
  have hd := (abs_sub_le (count W x z H * volume.real U) (∫ p in W, count U (-p) z H)
    (count U x z H * volume.real W)).trans (add_le_add h₁' h₂)
  have hsum : e * H ^ 2 * volume.real U + e * H ^ 2 * volume.real W =
      ε * c * H ^ 2 * volume.real U / 2 := by
    dsimp [e]
    field_simp
    dsimp [M]
  rw [hsum] at hd
  have hp : 0 < count U x z H := (by positivity : 0 < c * H ^ 2).trans_le (hl x z)
  rw [div_sub_div _ _ hp.ne' hpos.ne', abs_div, abs_of_pos (mul_pos hp hpos),
    div_lt_iff₀ (mul_pos hp hpos)]
  apply hd.trans_lt
  have hl' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hl x z) hpos.le) hε.le
  have hstrict : 0 < ε * c * H ^ 2 * volume.real U := by positivity
  nlinarith only [hl', hstrict]

end TDCSG.Walls.PatchFrequency

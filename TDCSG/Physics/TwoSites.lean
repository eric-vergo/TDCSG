/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.TwoSitesBasic
import TDCSG.Walls.StarModelControls
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Logical leakage from two occupied physical sites -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Walls.OrbitMeter
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.SiteDecoder
open scoped lp

namespace TDCSG.Physics.TwoSites

variable {r s : ℝ} {C : Code (pair r s)} {t z : ℂ}

private theorem area_sum_pos (C : Code (pair r s)) :
    0 < volume.real (closedSublevel r) + volume.real (closedSublevel s) :=
  add_pos (area_pos (C.above false)) (area_pos (C.above true))

theorem overlap_eq_left (hrs : r < s) (hz : ‖z‖ ≤ s - r) :
    overlap r s z = closedSublevel r := by
  refine inter_eq_left.mpr fun x hx ↦ ?_
  have hn : -x ∈ closedSublevel r := by simpa [closedSublevel, seedThreshold_neg] using hx
  apply strictSublevelClosure_subset_closedSublevel s
    (closedBall_subset_strictSublevelClosure hrs hn ?_)
  exact mem_closedBall.mpr (by simpa [dist_eq_norm] using hz)

/-- When the second displacement fits inside the radius difference, the
larger window accepts every offset selected at the origin. -/
theorem joint_true_eq_profile (h : Swapped C t) (hrs : r < s) (hz : ‖z‖ ≤ s - r) :
    joint C z true = C.profile 0 := by
  rw [joint_eq h hrs.le, h.profile_zero, min_eq_left hrs.le]
  rw [show pair r s true = s from rfl, overlap_eq_left hrs hz]

private theorem overlap_volume_lt (hr : criticalRadius 5 < r) (hz : z ≠ 0) :
    volume.real (overlap r r z) < volume.real (closedSublevel r) := by
  let K := closedSublevel r
  have hK : volume K ≠ ⊤ := (isCompact_closedSublevel r).measure_lt_top.ne
  have hsub : overlap r r z ⊆ K := inter_subset_left
  have hpos : 0 < volume.real K := area_pos hr
  have hnorm (x : ℂ) (hx : x ∈ K) : ‖x‖ ≤ r + 1 :=
    TDCSG.Walls.StarModel.norm_le_add_one hx
  by_contra! hge
  have he : overlap r r z =ᵐ[volume] K := by
    refine ae_eq_of_subset_of_measure_ge hsub ?_
      (isCompact_overlap r r z).measurableSet.nullMeasurableSet hK
    exact (ENNReal.toReal_le_toReal hK (ne_top_of_le_ne_top hK (measure_mono hsub))).mp hge
  have hstep : ∀ᵐ x ∂volume, x ∈ K → x + (-z) ∈ K := by
    filter_upwards [he] with x hx hxK
    have ho : x ∈ overlap r r z := hx.mpr hxK
    have hm : z - x ∈ K := ho.2
    have hh : x + (-z) = -(z - x) := by ring
    change seedThreshold 5 (x + (-z)) ≤ r
    rw [hh, seedThreshold_neg]
    exact hm
  have hall (n : ℕ) : ∀ᵐ x ∂volume, x ∈ K → x + n • (-z) ∈ K := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hshift := (quasiMeasurePreserving_add_left volume (n • (-z))).ae hstep
      filter_upwards [ih, hshift] with x hx hy hxK
      simpa only [add_comm (n • (-z)) x, Nat.succ_eq_add_one, add_nsmul, one_nsmul, add_assoc]
        using hy (by simpa only [add_comm (n • (-z)) x] using hx hxK)
  have hzpos := norm_pos_iff.mpr hz
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (r + 1) / ‖z‖)
  have hlarge := (div_lt_iff₀ hzpos).mp hn
  have hzero : ∀ᵐ x ∂volume, x ∉ K := by
    filter_upwards [hall n] with x hx hxK
    have hdist := norm_sub_le (x + n • (-z)) x
    rw [add_sub_cancel_left, RCLike.norm_nsmul (K := ℂ), norm_neg, nsmul_eq_mul] at hdist
    linarith [hnorm x hxK, hnorm _ (hx hxK)]
  have hnull : volume K = 0 := by
    have heq : {x | ¬ x ∉ K} = K := by ext; simp
    simpa only [heq] using ae_iff.mp hzero
  exact hpos.ne' (by simp [Measure.real, hnull])

/-- Distinct arbitrarily close radii admit two-site leakage at every nonzero
physical displacement no greater than their difference. -/
theorem joint_small (h : Swapped C t) (hrs : r < s) (hz₀ : z ≠ 0) (hz : ‖z‖ ≤ s - r) :
    joint C z false < C.profile 0 ∧ joint C z true = C.profile 0 := by
  refine ⟨?_, joint_true_eq_profile h hrs hz⟩
  rw [joint_eq h hrs.le, h.profile_zero, min_eq_left hrs.le]
  exact div_lt_div_of_pos_right (overlap_volume_lt (C.above false) hz₀) (area_sum_pos C)

/-- At physical displacement ten, two radius-four windows touch at one offset. -/
theorem overlap_four_four : overlap 4 4 10 = {5} := by
  ext x
  change (x ∈ closedSublevel 4 ∧ 10 - x ∈ closedSublevel 4) ↔ x = 5
  constructor
  · rintro ⟨hx, hy⟩
    have hx' : ‖x‖ ≤ 5 := by
      linarith [TDCSG.Walls.StarModel.norm_le_add_one hx]
    have hy' : ‖x - 5 - 5‖ ≤ 5 := by
      have he : x - 5 - 5 = -(10 - x) := by ring
      rw [he, norm_neg]
      linarith [TDCSG.Walls.StarModel.norm_le_add_one hy]
    have hp := parallelogram_law_with_norm ℝ (x - 5) 5
    norm_num at hp
    by_contra hn
    have hpos : 0 < ‖x - 5‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    nlinarith [norm_nonneg x, norm_nonneg (x - 5 - 5)]
  · rintro rfl
    have hf : (5 : ℂ) ∈ closedSublevel 4 := TDCSG.Walls.StarModel.threshold_five.le
    norm_num
    exact hf

private theorem necklaceRadius_le_four : necklaceRadius 5 ≤ 4 := by
  rw [necklaceRadius_five]
  have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.sqrt_nonneg 5]⟩)
  linarith

private theorem window_eq_union {r : ℝ} (hr : 4 ≤ r) :
    closedSublevel r = closedUnion r :=
  (closedSublevel_eq_closedUnion_iff
    (TDCSG.Walls.StarModel.critical_lt_four.le.trans hr)).mpr (necklaceRadius_le_four.trans hr)

/-- A positive-area disk fits the radius-four and translated radius-five windows. -/
theorem closedBall_subset_four_five :
    closedBall (9 / 2 : ℂ) (1 / 2) ⊆ overlap 4 5 10 := by
  intro x hx
  have hx' : dist x (9 / 2 : ℂ) ≤ 1 / 2 := mem_closedBall.mp hx
  have h1 : dist (9 / 2 : ℂ) 1 = 7 / 2 := by norm_num [dist_eq_norm, Complex.norm_div]
  have h2 : dist (9 / 2 : ℂ) 9 = 9 / 2 := by
    rw [dist_eq_norm, show (9 / 2 : ℂ) - 9 = -(9 / 2) by ring, norm_neg]
    norm_num [Complex.norm_div]
  change x ∈ closedSublevel 4 ∧ 10 - x ∈ closedSublevel 5
  rw [window_eq_union (r := 4) le_rfl, window_eq_union (r := 5) (by norm_num)]
  refine ⟨Or.inr (mem_closedBall.mpr ?_), Or.inr (mem_closedBall.mpr ?_)⟩
  · change dist x 1 ≤ 4
    linarith [dist_triangle x (9 / 2 : ℂ) (1 : ℂ)]
  · change dist (10 - x) 1 ≤ 5
    have he : dist (10 - x) 1 = dist x 9 := by
      rw [dist_eq_norm, dist_eq_norm, show (10 - x : ℂ) - 1 = -(x - 9) by ring, norm_neg]
    rw [he]
    linarith [dist_triangle x (9 / 2 : ℂ) (9 : ℂ)]

private theorem area_closedBall (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ 2 * Real.pi := by
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]

private theorem area_le_two_disks {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedSublevel r) ≤ 2 * r ^ 2 * Real.pi := by
  have hc : IsCompact (closedUnion r) :=
    (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)
  refine (measureReal_mono (μ := volume) (closedSublevel_subset_closedUnion r)
    hc.measure_lt_top.ne).trans ?_
  calc
    volume.real (closedUnion r) ≤ volume.real (leftDisk r) + volume.real (rightDisk r) :=
      measureReal_union_le _ _
    _ = 2 * r ^ 2 * Real.pi := by
      rw [leftDisk, rightDisk, area_closedBall _ hr, area_closedBall _ hr]
      ring

private theorem joint_four_false {C : Code (pair 4 s)} (h : Swapped C t) (hs : 4 ≤ s) :
    joint C 10 false = 0 := by
  rw [joint_eq h hs, show pair 4 s false = 4 from rfl, overlap_four_four]
  simp [Measure.real, measure_singleton]

/-- With no sector register, simultaneous occupation distinguishes the two
logical basis states at radii four and five. -/
theorem joint_four_five {C : Code (pair 4 5)} (h : Swapped C t) :
    joint C 10 false = 0 ∧ 1 / 328 ≤ joint C 10 true := by
  refine ⟨joint_four_false h (by norm_num), ?_⟩
  rw [joint_eq h (by norm_num), show pair 4 5 true = 5 from rfl]
  have hmin := measureReal_mono (μ := volume) closedBall_subset_four_five
    (isCompact_overlap 4 5 10).measure_lt_top.ne
  rw [area_closedBall _ (by norm_num)] at hmin
  have hmax : volume.real (closedSublevel 4) + volume.real (closedSublevel 5) ≤ 82 * Real.pi := by
    linarith [area_le_two_disks (r := 4) (by norm_num), area_le_two_disks (r := 5) (by norm_num)]
  exact (le_div_iff₀ (area_sum_pos C)).mpr (by linarith)

theorem joint_four_fourteen {C : Code (pair 4 14)} (h : Swapped C t) :
    joint C 10 false = 0 ∧ joint C 10 true = C.profile 0 :=
  ⟨joint_four_false h (by norm_num), joint_true_eq_profile h (by norm_num) (by norm_num)⟩

/-- Copying only the conjunction of the two occupation bits at radii four
and five precludes an exact isometric decoder with any syndrome. -/
theorem not_restores_four_five {C : Code (pair 4 5)} (h : Swapped C t)
    {L η : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (D : Space Bool →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))) :
    ¬ Restores (bit C.encoder (event (pair 4 5) 10)) D := by
  obtain ⟨hz, hp⟩ := joint_four_five h
  have hpos : 0 < joint C 10 true := (by norm_num : 0 < (1 : ℝ) / 328).trans_le hp
  exact not_restores (hz.trans_lt hpos).ne D

end TDCSG.Physics.TwoSites

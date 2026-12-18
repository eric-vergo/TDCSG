/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.LineSafeChord
public import Mathlib.MeasureTheory.Measure.Hausdorff
import TDCSG.Physics.Cloud
import Mathlib.Order.Interval.Set.Infinite

/-! # Local length estimates for fivefold barriers -/

@[expose] public noncomputable section

open Metric Set MeasureTheory TDCSG.Suspension
open TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family TDCSG.Walls.OrbitMeter
open scoped ENNReal

namespace TDCSG.ThinWall

local notation "R" => criticalRadius 5
local notation "bad" D => ⋃ u ∈ chordPrefixes, badShift D u

variable {r : ℝ} {x : ℂ} {D : Set ℂ}

/-- A barrier leaving only finite components must block some prefix at every central shift. -/
theorem closedBall_subset_badShifts (hr : R < r) (hx : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hf : ∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite) :
    closedBall (0 : ℂ) (r - R) ⊆ bad D := by
  have hs : orbit 5 5 r r x ∩ ball 0 (r - R) ⊆ bad D := by
    rintro a ⟨ha, hb⟩
    by_contra hn
    have hm : Ioo (-1 : ℝ) 1 ⊆ (fun t ↦ a + fiveChord.point t) ⁻¹' component 5 r D a := by
      intro t ht
      have ht' := chord_subset hb (fun u hu h ↦ hn (mem_iUnion₂.mpr ⟨u, hu, h⟩)) ht
      rwa [(hf a ha).isClosed.closure_eq] at ht'
    have hi : Function.Injective (fun t : ℝ ↦ a + fiveChord.point t) := by
      intro s t h
      rw [add_right_inj, Chord.point, Chord.point, Complex.real_smul, Complex.real_smul,
        mul_left_inj' fiveChord.dir_ne] at h
      exact Complex.ofReal_injective h
    have hinf := (Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).image hi.injOn
    exact hinf ((hf a ha).subset (image_subset_iff.mpr hm))
  have hd := (closedBall_subset_strictSublevelClosure hr
    (zero_mem_closedSublevel le_rfl)).trans (strictSublevelClosure_subset_closure_orbit hx)
  rw [← closure_ball _ (sub_ne_zero.mpr hr.ne')]
  refine closure_minimal (?_ : ball 0 (r - R) ⊆ bad D)
    (isClosed_biUnion_finset fun u _ ↦ badShift_closed hc u)
  intro a ha
  exact closure_minimal hs
    (isClosed_biUnion_finset fun u _ ↦ badShift_closed hc u)
    (isOpen_ball.closure_inter ⟨hd (ball_subset_closedBall ha), ha⟩)

/-- Global fivefold words preserve distances. -/
theorem isometry_five_word (u : List Letter) : Isometry (globalWord 5 u) := by
  rw [← run_disks]
  exact (disks 5).isometry_run u

private def unitDirection : ℂ := fiveChord.dir / (‖fiveChord.dir‖ : ℂ)

private lemma norm_unitDirection : ‖unitDirection‖ = 1 := by
  rw [unitDirection, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.mpr fiveChord.dir_ne)]

private def normalShift (z : ℂ) (t : ℝ) : ℂ :=
  z + (t : ℂ) * Complex.I * unitDirection

private lemma dist_normalShift (z : ℂ) (t : ℝ) : dist (normalShift z t) z = |t| := by
  simp [normalShift, dist_eq_norm, norm_unitDirection, Real.norm_eq_abs]

private lemma prefix_projection (u : List Letter) (z : ℂ) :
    ∃ p : ℂ → ℝ, LipschitzWith 1 p ∧ ∀ t q : ℝ,
      p (globalWord 5 u (normalShift z t + fiveChord.point q)) = t := by
  obtain ⟨k, b, _, hk⟩ := Five.globalWord_form u
  let v := Five.zeta ^ k * unitDirection
  have hv : ‖v‖ = 1 := by simp [v, norm_pow, Five.norm_zeta, norm_unitDirection]
  have hv' : v ≠ 0 := by simp [← norm_ne_zero_iff, hv]
  let p (y : ℂ) := (v⁻¹ * (y - globalWord 5 u z)).im
  refine ⟨p, ?_, fun t q ↦ ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro y y'
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    rw [dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv, hv,
      inv_one, one_mul]
  · have hq : fiveChord.point q = (q : ℂ) * (‖fiveChord.dir‖ : ℂ) * unitDirection := by
      have hd : (‖fiveChord.dir‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fiveChord.dir_ne)
      rw [Chord.point, Complex.real_smul, unitDirection]
      field_simp
    have he : globalWord 5 u (normalShift z t + fiveChord.point q) - globalWord 5 u z =
        v * ((t : ℂ) * Complex.I + (q : ℂ) * (‖fiveChord.dir‖ : ℂ)) := by
      rw [hk, hk, normalShift, hq]
      dsimp only [v]
      ring
    dsimp only [p]
    rw [he, inv_mul_cancel_left₀ hv']
    simp

private lemma segment_mem_ball (u : List Letter) {z : ℂ} {ρ t q : ℝ}
    (ht : t ∈ Icc (-ρ) ρ) (hq : q ∈ Icc (-1 : ℝ) 1) :
    globalWord 5 u (normalShift z t + fiveChord.point q) ∈
      closedBall (globalWord 5 u z) (ρ + ‖fiveChord.dir‖) := by
  rw [mem_closedBall, (isometry_five_word u).dist_eq, add_comm ρ]
  refine (dist_triangle _ (normalShift z t) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, add_sub_cancel_left, Chord.point, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hq)
  · rw [dist_normalShift]
    exact abs_le.mpr ht

/-- Covering a ball of shifts requires at least its diameter in total local length
across the prefix images of the enlarged ball. -/
theorem diameter_le_sum_prefix_lengths {z : ℂ} {ρ : ℝ}
    (h : closedBall z ρ ⊆ bad D) :
    ENNReal.ofReal (2 * ρ) ≤ ∑ u ∈ chordPrefixes,
      μH[1] (D ∩ closedBall (globalWord 5 u z) (ρ + ‖fiveChord.dir‖)) := by
  classical
  choose p hp he using fun u : List Letter ↦ prefix_projection u z
  let A (u : List Letter) := D ∩ closedBall (globalWord 5 u z) (ρ + ‖fiveChord.dir‖)
  have hs : Icc (-ρ) ρ ⊆ ⋃ u ∈ chordPrefixes, p u '' A u := by
    intro t ht
    have hb : normalShift z t ∈ closedBall z ρ := by
      rw [mem_closedBall, dist_normalShift]
      exact abs_le.mpr ht
    obtain ⟨u, hu, q, hq, hD⟩ := mem_iUnion₂.mp (h hb)
    exact mem_iUnion₂.mpr ⟨u, hu, _, ⟨hD, segment_mem_ball u ht hq⟩, he u t q⟩
  have hm (u : List Letter) : volume (p u '' A u) ≤ μH[1] (A u) := by
    simpa [hausdorffMeasure_real] using (hp u).hausdorffMeasure_image_le zero_le_one (A u)
  rw [show 2 * ρ = ρ - -ρ by ring, ← Real.volume_Icc]
  exact (measure_mono hs).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u _ ↦ hm u))

/-- Every closed barrier of an infinite orbit has the linear global length bound
with the number of prefix words as multiplicity. -/
theorem linear_length_bound (hr : R < r) (hx : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hf : ∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite) :
    ENNReal.ofReal (2 * (r - R)) ≤ (chordPrefixes.card : ℝ≥0∞) * μH[1] D := by
  calc
    _ ≤ ∑ u ∈ chordPrefixes, μH[1] (D ∩ closedBall (globalWord 5 u 0) (r - R + ‖fiveChord.dir‖)) :=
      diameter_le_sum_prefix_lengths (closedBall_subset_badShifts hr hx hc hf)
    _ ≤ ∑ _u ∈ chordPrefixes, μH[1] D :=
      Finset.sum_le_sum fun _ _ ↦ measure_mono inter_subset_left
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end TDCSG.ThinWall

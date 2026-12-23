/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

open Filter Metric Set MeasureTheory
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel TDCSG.Walls.PatchFrequency

namespace TDCSG.PatchFrequencyReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

theorem singleton_frequency_one {r : ℝ} (hr : R < r) :
    frequency r {0} = 1 := by
  rw [frequency, body_zero]
  exact div_self (TDCSG.Physics.DiffuseWindow.area_pos hr).ne'

theorem unique_hit_in_every_centred_crop {H : ℝ} (hH : 0 ≤ H) :
    (labelOccurrences marker (sample 5 0 4) ∩ closedBall 0 H).ncard = 1 := by
  rw [marker_occurrences_four, singleton_inter_of_mem (mem_closedBall_self hH), ncard_singleton]

theorem marker_vanishes_uniformly {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x, T x ≤ 4 → ∀ i z, |rate (sample x i 4) marker z H| < ε := by
  simpa only [marker_frequency_four, sub_zero] using
    uniform_patch_frequency critical_lt_four marker_finite zero_mem_marker weight_marker hε

theorem exceptional_and_repetitive_rates {A : Set Label} (hf : A.Finite) (h₀ : 0 ∈ A)
    (hw : ∀ a ∈ A, weight a = 0) :
    ∃ x, T x < 4 ∧ (∀ i, IsRepetitive (sample x i 4)) ∧
      ¬ IsRepetitive (sample 5 0 4) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ H : ℝ in atTop, ∀ i z w,
        |rate (sample 5 0 4) A z H - rate (sample x i 4) A w H| < ε := by
  obtain ⟨x, hx, hrep⟩ := exists_repetitive critical_lt_four
  refine ⟨x, hx, hrep, exceptional_four.2, fun ε hε ↦ ?_⟩
  filter_upwards [uniform_patch_frequency critical_lt_four hf h₀ hw (half_pos hε)] with
    H hH i z w
  exact (abs_sub_le _ (frequency 4 A) _).trans_lt (by
    rw [abs_sub_comm (frequency 4 A)]
    linarith [hH 5 threshold_five.le 0 z, hH x hx.le i w])

theorem marker_eventually_positive {s : ℝ} (hs : 4 < s) :
    ∀ᶠ H : ℝ in atTop, ∀ x, T x ≤ s → ∀ i z,
      frequency s marker / 2 < rate (sample x i s) marker z H := by
  filter_upwards [uniform_patch_frequency (critical_lt_four.trans hs) marker_finite
    zero_mem_marker weight_marker (half_pos (marker_frequency_pos hs))] with H hH x hx i z
  linarith [(abs_lt.mp (hH x hx i z)).1]

theorem finite_capture_with_frequency_change (H : ℝ) :
    ∃ s > 4, sample 5 0 s ∩ closedBall 0 H = sample 5 0 4 ∩ closedBall 0 H ∧
      frequency 4 marker = 0 ∧ 0 < frequency s marker := by
  obtain ⟨s, hs, he⟩ := TDCSG.Walls.StarMeter.crop_constant_right
    critical_lt_four threshold_five.le 0 0 H
  exact ⟨s, hs, he s ⟨hs.le, le_rfl⟩, marker_frequency_four, marker_frequency_pos hs⟩

theorem anchor_without_marker_frequency {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x, T x ≤ 4 → ∀ i z,
      |((exactOccurrences {0} {-cosetOffset} (sample x i 4) ∩ closedBall z H).ncard : ℝ) /
        (sample x i 4 ∩ closedBall z H).ncard - 1| < ε := by
  have hpos := TDCSG.Physics.DiffuseWindow.area_pos critical_lt_four
  have hnull : volume.real (body 4 marker) = 0 :=
    (div_eq_zero_iff.mp marker_frequency_four).resolve_right hpos.ne'
  have hB : ∀ a ∈ ({-cosetOffset} : Set Label), weight a = 0 := by simp [weight_cosetOffset]
  have he : rejectedBody 4 {0} {-cosetOffset} = body 4 marker := by
    simp [rejectedBody, marker, Set.pair_comm]
  have hsub : body 4 marker ⊆ closedSublevel 4 := body_subset_window zero_mem_marker
  have harea : volume.real (body 4 {0} \ rejectedBody 4 {0} {-cosetOffset}) /
      volume.real (closedSublevel 4) = 1 := by
    rw [body_zero, he, measureReal_sdiff hsub isClosed_body.measurableSet
      (isCompact_closedSublevel 4).measure_lt_top.ne, hnull, sub_zero, div_self hpos.ne']
  simpa only [harea] using uniform_exact_patch_frequency critical_lt_four (finite_singleton _)
    (finite_singleton _) (mem_singleton 0) (by simp) hB hε

theorem two_site_support_separates {r s : ℝ} (hr : R < r) (hrs : r < s) :
    {a : Label | weight a = 0 ∧ 0 < frequency r {0, a}} ≠
      {a : Label | weight a = 0 ∧ 0 < frequency s {0, a}} := by
  obtain ⟨a, ha, -, hz, hp⟩ := pair_frequency_separates hr hrs
  intro he
  have ham : a ∈ {b : Label | weight b = 0 ∧ 0 < frequency r {0, b}} := he ▸ ⟨ha, hp⟩
  exact lt_irrefl (0 : ℝ) (hz ▸ ham.2)

end TDCSG.PatchFrequencyReview

#print axioms TDCSG.Walls.PatchFrequency.uniform_count_comparison
#print axioms TDCSG.Walls.PatchFrequency.uniform_count_ratio
#print axioms TDCSG.Walls.PatchFrequency.volume_frontier_body
#print axioms TDCSG.Walls.PatchFrequency.uniform_patch_frequency
#print axioms TDCSG.Walls.PatchFrequency.uniform_exact_patch_frequency
#print axioms TDCSG.Walls.PatchFrequency.frequency_pos_iff
#print axioms TDCSG.Walls.PatchFrequency.marker_occurrences_four
#print axioms TDCSG.Walls.PatchFrequency.marker_frequency_four
#print axioms TDCSG.Walls.PatchFrequency.marker_frequency_pos
#print axioms TDCSG.Walls.PatchFrequency.pair_frequency_separates

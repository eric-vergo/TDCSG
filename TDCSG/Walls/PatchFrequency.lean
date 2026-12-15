/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PatchFrequencyAverage
public import TDCSG.Walls.PatchFrequencyWindow
import TDCSG.Physics.DiffuseWindowBasic

/-!
# Uniform patch frequencies of fivefold orbit charts
-/

@[expose] public section

open Filter Metric Set MeasureTheory
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel

namespace TDCSG.Walls.PatchFrequency

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- The physical placement area divided by the full window area. -/
noncomputable def frequency (r : ℝ) (A : Set Label) : ℝ :=
  volume.real (body r A) / volume.real (closedSublevel r)

variable {r : ℝ} {A : Set Label}

/-- The limiting occupied-anchor fraction is independent of the seed, chart
and crop centre, including at nonrepetitive charts. -/
theorem uniform_patch_frequency (hr : R < r) (hf : A.Finite) (h₀ : 0 ∈ A)
    (hw : ∀ a ∈ A, weight a = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x, T x ≤ r → ∀ i z,
      |rate (sample x i r) A z H - frequency r A| < ε := by
  filter_upwards [uniform_count_ratio (isCompact_body h₀) (volume_frontier_body hr hf)
    (isCompact_closedSublevel r) (volume_frontier_window hr)
    (TDCSG.Physics.DiffuseWindow.area_pos hr) hε] with H hH x hx i z
  rw [rate_eq hr hx i z H h₀ hw, frequency]
  exact hH _ _

/-- An occupied pattern has positive frequency exactly when it fits at a
strictly smaller radius. -/
theorem frequency_pos_iff (hr : R < r) (hf : A.Finite) (h₀ : 0 ∈ A) :
    0 < frequency r A ↔ ∃ s ∈ placementRadii A, s < r := by
  rw [frequency, div_pos_iff_of_pos_right (TDCSG.Physics.DiffuseWindow.area_pos hr)]
  exact volumeReal_body_pos_iff hr hf h₀

/-- The ordered pair certifying the radius-four exceptional orbit. -/
def marker : Set Label := {0, -cosetOffset}

theorem marker_finite : marker.Finite := (finite_singleton _).insert _

theorem zero_mem_marker : 0 ∈ marker := mem_insert ..

theorem weight_marker (a : Label) (ha : a ∈ marker) : weight a = 0 := by
  rcases show a = 0 ∨ a = -cosetOffset from by simpa [marker] using ha with rfl | rfl
  · exact map_zero _
  · rw [map_neg, weight_cosetOffset, neg_zero]

/-- The marked relative label describes the ordered pair in internal coordinates. -/
theorem mem_marker_occurrences {S : Set ℂ} {u : ℂ} :
    u ∈ labelOccurrences marker S ↔ u ∈ S ∧ u - internal cosetOffset ∈ S := by
  have hzero : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  have hneg : internal (-cosetOffset) = -internal cosetOffset := by
    simpa only [zero_sub, hzero] using internal_sub 0 cosetOffset
  simp [labelOccurrences, marker, hzero, hneg, sub_eq_add_neg, add_comm]

/-- The chart from five contains one actual hit of the marker. -/
theorem marker_occurrences_four : labelOccurrences marker (sample 5 0 4) = {0} := by
  ext u
  rw [mem_marker_occurrences, unique_pair_four, mem_singleton_iff]

private theorem marker_placement_iff {s : ℝ} :
    s ∈ placementRadii marker ↔ 4 ≤ s := by
  constructor
  · rintro ⟨p, hp⟩
    have h₁ := norm_le_add_one (show T p ≤ s by simpa using hp 0 zero_mem_marker)
    have he : p + 2 * proj (-cosetOffset) = p - 10 := by
      rw [map_neg, proj_cosetOffset]
      ring
    have h₂ := norm_le_add_one (show T (p - 10) ≤ s by
      rw [← he]
      exact hp (-cosetOffset) (mem_insert_of_mem _ (mem_singleton _)))
    have h := norm_sub_le p (p - 10)
    norm_num at h
    linarith
  · intro hs
    refine ⟨5, fun a ha ↦ ?_⟩
    rcases show a = 0 ∨ a = -cosetOffset from by simpa [marker] using ha with rfl | rfl
    · simpa [threshold_five] using hs
    · have he : (5 : ℂ) + 2 * proj (-cosetOffset) = -5 := by
        rw [map_neg, proj_cosetOffset]
        norm_num
      rw [he, seedThreshold_neg, threshold_five]
      exact hs

/-- The exact hit at four has zero limiting fraction in every eligible chart. -/
theorem marker_frequency_four : frequency 4 marker = 0 := by
  apply le_antisymm _ (div_nonneg measureReal_nonneg measureReal_nonneg)
  refine le_of_not_gt fun h ↦ ?_
  obtain ⟨s, hs, hlt⟩ := (frequency_pos_iff critical_lt_four marker_finite zero_mem_marker).mp h
  exact hlt.not_ge (marker_placement_iff.mp hs)

/-- Every strict enlargement turns the same ordered pair into a positive
frequency observation. -/
theorem marker_frequency_pos {s : ℝ} (hs : 4 < s) : 0 < frequency s marker :=
  (frequency_pos_iff (critical_lt_four.trans hs) marker_finite zero_mem_marker).mpr
    ⟨4, marker_placement_iff.mpr le_rfl, hs⟩

/-- Translations realizing all occupied offsets and none of the vacant offsets. -/
def exactOccurrences (A B : Set Label) (S : Set ℂ) : Set ℂ :=
  {u ∈ labelOccurrences A S | ∀ b ∈ B, internal b + u ∉ S}

/-- The placements which would wrongly admit at least one vacant offset. -/
def rejectedBody (r : ℝ) (A B : Set Label) : Set ℂ :=
  ⋃ b ∈ B, body r (insert b A)

variable {B : Set Label}

private theorem rejectedBody_subset : rejectedBody r A B ⊆ body r A := by
  intro p hp
  obtain ⟨b, hB, hb⟩ := mem_iUnion₂.mp hp
  exact fun a ha ↦ hb a (mem_insert_of_mem b ha)

private theorem isCompact_rejectedBody (hB : B.Finite) (h₀ : 0 ∈ A) :
    IsCompact (rejectedBody r A B) :=
  hB.isCompact_biUnion fun b _ ↦ isCompact_body (mem_insert_of_mem b h₀)

private theorem volume_frontier_rejectedBody (hr : R < r) (hA : A.Finite) (hB : B.Finite) :
    volume (frontier (rejectedBody r A B)) = 0 := by
  apply measure_mono_null (hB.frontier_biUnion_subset fun b ↦ body r (insert b A))
  rw [measure_biUnion_null_iff hB.countable]
  exact fun b _ ↦ volume_frontier_body hr (hA.insert b)

private theorem exact_count {x : ℂ} (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (z : ℂ) (H : ℝ)
    (h₀ : 0 ∈ A) (hA : ∀ a ∈ A, weight a = 0) (hB : ∀ b ∈ B, weight b = 0) :
    ((exactOccurrences A B (sample x i r) ∩ closedBall z H).ncard : ℝ) =
      count (body r A) (endpoint x i 0) z H -
        count (rejectedBody r A B) (endpoint x i 0) z H := by
  let V := closedBall z H
  let p := endpoint x i 0
  let W := body r A
  let U := rejectedBody r A B
  have hf : (labels W V p).Finite :=
    labels_finite (isCompact_body h₀).isBounded (isCompact_closedBall z H).isBounded
  have hs : labels U V p ⊆ labels W V p :=
    fun _ ⟨hw, hp, hq⟩ ↦ ⟨hw, rejectedBody_subset hp, hq⟩
  change _ = ((labels W V p).ncard : ℝ) - (labels U V p).ncard
  rw [← cast_ncard_sdiff hs hf]
  congr 1
  symm
  have hm (a : Label) (ha : weight a = 0) (b : Label) (hb : weight b = 0) :
      T (p + 2 * proj a + 2 * proj b) ≤ r ↔ internal b + internal a ∈ sample x i r := by
    rw [add_comm (internal b), ← internal_add,
      internal_mem_sample_iff hr hx i (by simp [ha, hb]), endpoint_add]
    simp [p, endpoint]
  have hmem (a : Label) (ha : weight a = 0) : p + 2 * proj a ∈ W \
      U ↔ internal a ∈ exactOccurrences A B (sample x i r) := by
    constructor
    · rintro ⟨hW, hnU⟩
      refine ⟨fun b hb ↦ (hm a ha b (hA b hb)).mp (hW b hb), fun b hb hmem ↦ hnU ?_⟩
      refine mem_iUnion₂.mpr ⟨b, hb, fun d hd ↦ ?_⟩
      rcases mem_insert_iff.mp hd with rfl | hd
      · exact (hm a ha _ (hB _ hb)).mpr hmem
      · exact hW d hd
    · rintro ⟨hpos, hneg⟩
      refine ⟨fun b hb ↦ (hm a ha b (hA b hb)).mpr (hpos b hb), fun hU ↦ ?_⟩
      obtain ⟨b, hb, h⟩ := mem_iUnion₂.mp hU
      exact hneg b hb ((hm a ha b (hB b hb)).mp (h b (mem_insert ..)))
  have hh (a : Label) :
      a ∈ labels W V p \ labels U V p ↔
      weight a = 0 ∧ internal a ∈ exactOccurrences A B (sample x i r) ∧ internal a ∈ V := by
    constructor
    · rintro ⟨⟨ha, hW, hV⟩, hnU⟩
      exact ⟨ha, (hmem a ha).mp ⟨hW, fun hU ↦ hnU ⟨ha, hU, hV⟩⟩, hV⟩
    · rintro ⟨ha, h, hV⟩
      obtain ⟨hW, hnU⟩ := (hmem a ha).mpr h
      exact ⟨⟨ha, hW, hV⟩, fun hb ↦ hnU hb.2.1⟩
  refine ncard_congr (fun a _ ↦ internal a) (fun a ha ↦ (hh a).mp ha |>.2)
    (fun a b ha hb he ↦
      eq_of_weight_internal (((hh a).mp ha).1.trans ((hh b).mp hb).1.symm) he) ?_
  rintro u ⟨hu, hV⟩
  have hzero : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  have hus : u ∈ sample x i r := by simpa [hzero] using hu.1 0 h₀
  obtain ⟨a, ha, rfl, -⟩ := hus
  exact ⟨a, (hh a).mpr ⟨ha, hu, hV⟩, rfl⟩

/-- Specifying finitely many vacant offsets still gives uniform patch
frequencies, with the area of the allowed and nonrejected placements. -/
theorem uniform_exact_patch_frequency (hr : R < r) (hfA : A.Finite) (hfB : B.Finite)
    (h₀ : 0 ∈ A) (hA : ∀ a ∈ A, weight a = 0) (hB : ∀ b ∈ B, weight b = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x, T x ≤ r → ∀ i z,
      |((exactOccurrences A B (sample x i r) ∩ closedBall z H).ncard : ℝ) /
        (sample x i r ∩ closedBall z H).ncard -
        volume.real (body r A \ rejectedBody r A B) / volume.real (closedSublevel r)| < ε := by
  have hK := isCompact_closedSublevel r
  have hN := volume_frontier_window hr
  have hP := TDCSG.Physics.DiffuseWindow.area_pos hr
  have hU := isCompact_rejectedBody (r := r) hfB h₀
  filter_upwards [uniform_count_ratio (isCompact_body h₀) (volume_frontier_body hr hfA)
    hK hN hP (half_pos hε),
    uniform_count_ratio hU (volume_frontier_rejectedBody hr hfA hfB) hK hN hP (half_pos hε)] with
    H h₁ h₂ x hx i z
  rw [exact_count hr hx i z H h₀ hA hB, sample_count hr hx i,
    measureReal_sdiff rejectedBody_subset hU.isClosed.measurableSet
      (isCompact_body h₀).measure_lt_top.ne, sub_div, sub_div, sub_sub_sub_comm]
  apply (abs_sub_le _ 0 _).trans_lt
  simp only [sub_zero, zero_sub, abs_neg]
  linarith [h₁ (endpoint x i 0) z, h₂ (endpoint x i 0) z]

/-- The support of the two-site frequencies distinguishes any two radii above
the first radius, using calibrated internal displacements. -/
theorem pair_frequency_separates {s : ℝ} (hr : R < r) (hrs : r < s) :
    ∃ a : Label, weight a = 0 ∧ proj a ≠ 0 ∧ frequency r {0, a} = 0 ∧
      0 < frequency s {0, a} := by
  obtain ⟨t, ht, p, hp, -, a, ha, hne, hprice, hpa, -⟩ := exceptional_pair_between hr.le hrs
  have hf : ({0, a} : Set Label).Finite := (finite_singleton _).insert _
  have h₀ : (0 : Label) ∈ ({0, a} : Set Label) := mem_insert ..
  have hm (q : ℂ) (u : ℝ) :
      (∀ b ∈ ({0, a} : Set Label), T (q + 2 * proj b) ≤ u) ↔
        max (T q) (T (q + 2 * proj a)) ≤ u := by
    simp [max_le_iff]
  have hz : frequency r ({0, a} : Set Label) = 0 := by
    apply le_antisymm _ (div_nonneg measureReal_nonneg measureReal_nonneg)
    refine le_of_not_gt fun h ↦ ?_
    obtain ⟨u, ⟨q, hq⟩, hu⟩ := (frequency_pos_iff hr hf h₀).mp h
    exact (hu.trans ht.1).not_ge
      ((hprice.2 (mem_range_self q)).trans ((hm q u).mp hq))
  refine ⟨a, ha, hne, hz, (frequency_pos_iff (hr.trans hrs) hf h₀).mpr ?_⟩
  exact ⟨t, ⟨p, (hm p t).mpr (max_le hp hpa)⟩, ht.2⟩

end TDCSG.Walls.PatchFrequency

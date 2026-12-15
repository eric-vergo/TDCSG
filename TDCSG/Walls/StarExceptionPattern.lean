/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModelRepetition

/-!
# Minimum placement radii for internal patterns

A finite list of occupied labels has bounded gaps above its first placement
radius. At the minimum, every occurrence uses a threshold contact.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- Some chart of an infinite orbit above the first radius fails to repeat. -/
def Exceptional (r : ℝ) : Prop :=
  R < r ∧ ∃ x : ℂ, T x ≤ r ∧ ∃ i, ¬ IsRepetitive (sample x i r)

/-- Radii permitting a common physical placement of the prescribed displacements. -/
def placementRadii (A : Set Label) : Set ℝ :=
  {s | ∃ p : ℂ, ∀ a ∈ A, T (p + 2 * proj a) ≤ s}

/-- Translations placing all prescribed internal points in the sample. -/
def labelOccurrences (A : Set Label) (S : Set ℂ) : Set ℂ :=
  {u | ∀ a ∈ A, internal a + u ∈ S}

variable {r s : ℝ} {x : ℂ} {i : Fin 5} {A : Set Label} {S : Set ℂ}

/-- Every nonempty finite pattern has an attained first placement radius. -/
theorem exists_placement_minimum (hf : A.Finite) (hn : A.Nonempty) :
    ∃ r, IsLeast (placementRadii A) r := by
  have hne := hf.toFinset_nonempty.mpr hn
  let f := fun p : ℂ ↦ hf.toFinset.sup' hne fun a ↦ T (p + 2 * proj a)
  have hc : Continuous f := Continuous.finset_sup'_apply
    (f := fun a p ↦ T (p + 2 * proj a)) hne fun _ _ ↦
      continuous_threshold.comp (continuous_id.add continuous_const)
  have he (p : ℂ) (r : ℝ) : f p ≤ r ↔ ∀ a ∈ A, T (p + 2 * proj a) ≤ r := by
    simp only [f, Finset.sup'_le_iff, hf.mem_toFinset]
  obtain ⟨a, ha⟩ := hn
  let K := (fun z ↦ z - 2 * proj a) '' OrbitMeter.closedSublevel (f 0)
  have hk : IsCompact K := (OrbitMeter.isCompact_closedSublevel _).image
    (continuous_id.sub continuous_const)
  have hmem (p : ℂ) (h : f p ≤ f 0) : p ∈ K :=
    ⟨p + 2 * proj a, (he p _).mp h a ha, add_sub_cancel_right ..⟩
  obtain ⟨p, -, hp⟩ := hk.exists_isMinOn ⟨0, hmem 0 le_rfl⟩ hc.continuousOn
  refine ⟨f p, ⟨p, (he p _).mp le_rfl⟩, ?_⟩
  rintro s ⟨q, hq⟩
  apply le_trans _ ((he q _).mpr hq)
  rcases le_total (f q) (f 0) with h | h
  · exact hp (hmem q h)
  · exact (hp (hmem 0 le_rfl)).trans h

private theorem infinite_of_relativelyDense (hd : RelativelyDense S) : S.Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := hf.isBounded.exists_norm_le
  obtain ⟨d, -, h⟩ := hd
  let z : ℂ := ((B + d + 1 : ℝ) : ℂ)
  obtain ⟨w, hw, hh⟩ := h z
  have hz : B + d + 1 ≤ ‖z‖ := by
    rw [show z = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  linarith [norm_sub_norm_le z w, hB w hw]

/-- A strictly cheaper placement forces bounded gaps in every eligible chart. -/
theorem relativelyDense_labelOccurrences (hr : R < r) (hx : T x ≤ r) (i : Fin 5)
    (hf : A.Finite) (hw : ∀ a ∈ A, weight a = 0) (hs : s ∈ placementRadii A)
    (hsr : s < r) : RelativelyDense (labelOccurrences A (sample x i r)) := by
  let U (a : Label) := {p : ℂ | T (p + 2 * proj a) < r}
  have ho : IsOpen (⋂ a ∈ A, U a) := hf.isOpen_biInter fun _ _ ↦
    isOpen_lt (continuous_threshold.comp (continuous_id.add continuous_const)) continuous_const
  obtain ⟨p, hp⟩ := hs
  have hn : (⋂ a ∈ A, U a).Nonempty :=
    ⟨p, mem_iInter₂.mpr fun a ha ↦ (hp a ha).trans_lt hsr⟩
  apply (relativelyDense_chart x i ho hn).mono
  rintro _ ⟨b, hb, rfl, h⟩ a ha
  rw [add_comm, ← internal_add, internal_mem_sample_iff hr hx i
    (by rw [map_add, hb, hw a ha, add_zero]), endpoint_add]
  exact (show T _ < r from mem_iInter₂.mp h a ha).le

private theorem occurrence_placement (hr : R < r) (hx : T x ≤ r)
    (hn : A.Nonempty) (hw : ∀ a ∈ A, weight a = 0) {u : ℂ}
    (hu : u ∈ labelOccurrences A (sample x i r)) :
    ∃ b : Label, weight b = 0 ∧ internal b = u ∧ ∀ a ∈ A, T (endpoint x i (b + a)) ≤ r := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨c, hc, he, -⟩ := hu a ha
  let b := c - a
  have hb : weight b = 0 := by rw [show b = _ from rfl, map_sub, hc, hw _ ha, sub_zero]
  have hi : internal b = u := by
    rw [show b = _ from rfl, internal_sub, ← he, add_sub_cancel_left]
  refine ⟨b, hb, hi, fun d hd ↦ ?_⟩
  rw [← internal_mem_sample_iff hr hx i (by rw [map_add, hb, hw _ hd, add_zero]),
    internal_add, hi, add_comm]
  exact hu d hd

/-- At the minimum radius every placement touches the threshold. -/
theorem placement_contact (hf : A.Finite) (hn : A.Nonempty)
    (hmin : IsLeast (placementRadii A) r) (p : ℂ) :
    ∃ a ∈ A, r ≤ T (p + 2 * proj a) := by
  obtain ⟨a, ha, hmax⟩ := hf.toFinset.exists_max_image (fun a ↦ T (p + 2 * proj a))
    (hf.toFinset_nonempty.mpr hn)
  exact ⟨a, hf.mem_toFinset.mp ha, hmin.2 ⟨p, fun b hb ↦ hmax b (hf.mem_toFinset.mpr hb)⟩⟩

/-- On its first placement radius a finite pattern occurs only finitely often
in each chart. -/
theorem finite_labelOccurrences (hr : R < r) (hx : T x ≤ r) (i : Fin 5)
    (hf : A.Finite) (hn : A.Nonempty) (hw : ∀ a ∈ A, weight a = 0)
    (hmin : IsLeast (placementRadii A) r) :
    (labelOccurrences A (sample x i r)).Finite := by
  let C := {a : Label | weight a = 0 ∧ T (endpoint x i a) = r}
  apply (hf.biUnion (t := fun a ↦ (fun c ↦ internal c - internal a) '' C)
    (fun _ _ ↦ (finite_contacts hr hx i).image _)).subset
  intro u hu
  obtain ⟨b, hb, rfl, ht⟩ := occurrence_placement hr hx hn hw hu
  obtain ⟨a, ha, hle⟩ := placement_contact hf hn hmin (endpoint x i b)
  refine mem_iUnion₂.mpr ⟨a, ha, b + a, ⟨by rw [map_add, hb, hw a ha, add_zero],
    le_antisymm (ht a ha) (by rwa [endpoint_add])⟩, ?_⟩
  simp only [internal_add, add_sub_cancel_right]

/-- For a pattern that occurs, finite multiplicity characterizes the minimum. -/
theorem finite_labelOccurrences_iff (hr : R < r) (hx : T x ≤ r) (hf : A.Finite)
    (hn : A.Nonempty) (hw : ∀ a ∈ A, weight a = 0)
    (ho : (labelOccurrences A (sample x i r)).Nonempty) :
    (labelOccurrences A (sample x i r)).Finite ↔ IsLeast (placementRadii A) r := by
  refine ⟨fun h ↦ ?_, finite_labelOccurrences hr hx i hf hn hw⟩
  obtain ⟨u, hu⟩ := ho
  obtain ⟨b, -, -, ht⟩ := occurrence_placement hr hx hn hw hu
  refine ⟨⟨endpoint x i b, fun a ha ↦ by rw [← endpoint_add]; exact ht a ha⟩, ?_⟩
  intro s hs
  exact le_of_not_gt fun hsr ↦ infinite_of_relativelyDense
    (relativelyDense_labelOccurrences hr hx i hf hw hs hsr) h

/-- A nonempty finite list of translations of a finite pattern rules out
repetition of the whole set. -/
theorem not_repetitive_of_finite_labelOccurrences (hf : A.Finite)
    (ho : (labelOccurrences A S).Nonempty) (hm : (labelOccurrences A S).Finite) :
    ¬ IsRepetitive S := by
  intro h
  obtain ⟨u, hu⟩ := ho
  obtain ⟨B, hB⟩ := (hf.image (fun a ↦ internal a + u)).isBounded.exists_norm_le
  apply infinite_of_relativelyDense (h 0 (max B 0) (le_max_right ..))
  apply (hm.image (fun t ↦ t - u)).subset
  intro t ht
  refine ⟨u + t, ?_, add_sub_cancel_left ..⟩
  intro a ha
  rw [← add_assoc]
  have hle : ‖internal a + u - 0‖ ≤ max B 0 := by
    rw [sub_zero]
    exact (hB _ (mem_image_of_mem _ ha)).trans (le_max_left ..)
  exact (ht _ hle).mp (hu a ha)

/-- A failed chart gives a finite pattern with its minimum attained at
the chart base, before adding any label displacements. -/
theorem minimum_of_not_repetitive (hr : R < r) (hx : T x ≤ r)
    (h : ¬ IsRepetitive (sample x i r)) :
    ∃ A : Set Label, A.Finite ∧ A.Nonempty ∧ (∀ a ∈ A, weight a = 0) ∧
      IsLeast (placementRadii A) r ∧ ∀ a ∈ A, T (endpoint x i a) ≤ r := by
  obtain ⟨P, hs, hf, hn, ht⟩ := unique_positive_pattern hr hx
    (fun hj ↦ h ((repetitive_iff_joint hr hx i).mpr hj))
  have hsub : P ⊆ internal '' {a : Label | weight a = 0} := by
    intro u hu
    obtain ⟨a, ha, rfl, -⟩ := hs hu
    exact ⟨a, ha, rfl⟩
  obtain ⟨A, hw, ha, rfl⟩ := hf.exists_subset_finite_image_eq hsub
  have hn' := image_nonempty.mp hn
  have ho : (labelOccurrences A (sample x i r)).Nonempty :=
    ⟨0, fun a h ↦ by rw [add_zero]; exact hs (mem_image_of_mem _ h)⟩
  refine ⟨A, ha, hn', fun _ h ↦ hw h,
    (finite_labelOccurrences_iff hr hx ha hn' (fun _ h ↦ hw h) ho).mp ?_,
    fun a h ↦ (internal_mem_sample_iff hr hx i (hw h)).mp (hs (mem_image_of_mem _ h))⟩
  apply (finite_singleton 0).subset
  intro t h
  apply ht
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

/-- Exceptional radii are precisely the attained minimum placement radii
of nonempty finite weight-zero patterns above the first radius. -/
theorem exceptional_iff_minimum (hr : R < r) :
    Exceptional r ↔ ∃ A : Set Label, A.Finite ∧ A.Nonempty ∧
      (∀ a ∈ A, weight a = 0) ∧ IsLeast (placementRadii A) r := by
  constructor
  · rintro ⟨-, x, hx, i, hi⟩
    obtain ⟨A, hf, hn, hw, hm, -⟩ := minimum_of_not_repetitive hr hx hi
    exact ⟨A, hf, hn, hw, hm⟩
  rintro ⟨A, hf, hn, hw, hm⟩
  obtain ⟨p, hp⟩ := hm.1
  obtain ⟨a, ha⟩ := hn
  let x := p + 2 * proj a
  have hx : T x ≤ r := hp a ha
  refine ⟨hr, x, hx, 0, not_repetitive_of_finite_labelOccurrences hf ?_
    (finite_labelOccurrences hr hx 0 hf ⟨a, ha⟩ hw hm)⟩
  refine ⟨-internal a, fun b hb ↦ ?_⟩
  rw [← sub_eq_add_neg, ← internal_sub, internal_mem_sample_iff hr hx 0
    (by rw [map_sub, hw _ hb, hw _ ha, sub_zero]), endpoint_zero_index, map_sub,
    show x + 2 * (proj b - proj a) = p + 2 * proj b by dsimp [x]; ring]
  exact hp b hb

end TDCSG.Walls.StarModel

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModel

/-!
# Repetition of a complete internal chart

If the finitely many threshold contacts can move together into the strict
window, every exact patch recurs with bounded gaps. Otherwise a finite
collection of occupied points occurs only once.
-/

public section

open Filter Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open scoped Topology Pointwise

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r : ℝ} {x : ℂ} {i : Fin 5}

private theorem near_sign (z : ℂ) (r : ℝ) :
    ∀ᶠ v : ℂ in 𝓝 0, (T z < r → T (z + v) < r) ∧ (r < T z → r < T (z + v)) := by
  have h : Tendsto (fun v ↦ T (z + v)) (𝓝 0) (𝓝 (T z)) := by
    have hc : Continuous fun v ↦ T (z + v) :=
      continuous_threshold.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using hc.tendsto 0
  rcases lt_trichotomy (T z) r with hl | he | hg
  · exact (h.eventually (gt_mem_nhds hl)).mono fun _ hv ↦
      ⟨fun _ ↦ hv, fun h ↦ (hl.not_ge h.le).elim⟩
  · exact Eventually.of_forall fun _ ↦ ⟨fun h ↦ (he.not_lt h).elim, fun h ↦ (he.not_gt h).elim⟩
  · exact (h.eventually (lt_mem_nhds hg)).mono fun _ hv ↦
      ⟨fun h ↦ (hg.not_ge h.le).elim, fun _ ↦ hv⟩

/-- For a bounded internal observation, a nonempty open set of physical shifts
preserves all membership decisions, including rejected labels. -/
theorem Joint.open_shifts (hj : Joint r x i) (H : ℝ) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ∀ v ∈ U,
      ∀ a : Label, weight a = 0 → ‖internal a‖ ≤ H →
        (T (endpoint x i a) ≤ r ↔ T (endpoint x i a + v) ≤ r) := by
  let B := r + 2 + ‖endpoint x i 0‖
  let F := {a : Label | weight a = 0 ∧ ‖proj a‖ ≤ B ∧ ‖internal a‖ ≤ H}
  have hf : F.Finite := finite_window ..
  have hnear : ∀ᶠ v : ℂ in 𝓝 0, ∀ a ∈ F,
      (T (endpoint x i a) < r → T (endpoint x i a + v) < r) ∧
      (r < T (endpoint x i a) → r < T (endpoint x i a + v)) :=
    (eventually_all_finite hf).mpr fun _ _ ↦ near_sign ..
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨v, hv, hmove⟩ := hj (min δ 1) (lt_min hδ zero_lt_one)
  obtain ⟨hvδ, hv₁⟩ := lt_min_iff.mp hv
  have hs' := hs (y := v) (by simpa using hvδ)
  have hstay : ∀ᶠ u : ℂ in 𝓝 v, ∀ a ∈ F,
      T (endpoint x i a) ≤ r ↔ T (endpoint x i a + u) ≤ r := by
    rw [eventually_all_finite hf]
    intro a ha
    let z := endpoint x i a
    have ht : Continuous fun u : ℂ ↦ T (z + u) :=
      continuous_threshold.comp (continuous_const.add continuous_id)
    rcases le_or_gt (T z) r with h | h
    · have hlt : T (z + v) < r := h.eq_or_lt.elim (hmove a ha.1) (hs' a ha).1
      exact (ht.continuousAt.eventually (gt_mem_nhds hlt)).mono fun _ h' ↦ iff_of_true h h'.le
    · exact (ht.continuousAt.eventually (lt_mem_nhds ((hs' a ha).2 h))).mono
        fun _ h' ↦ iff_of_false h.not_ge h'.not_ge
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_norm.continuousAt.eventually (gt_mem_nhds hv₁)).and hstay)
  refine ⟨ball v ε, isOpen_ball, ⟨v, mem_ball_self hε⟩, fun u hu a ha hi ↦ ?_⟩
  obtain ⟨hu₁, he'⟩ := he hu
  by_cases hp : ‖proj a‖ ≤ B
  · exact he' a ⟨ha, hp, hi⟩
  · exact iff_of_false (fun hm ↦ hp (proj_bound (v := 0) (by simp) (by simpa using hm)))
      (fun hm ↦ hp (proj_bound hu₁.le hm))

/-- A simultaneous strict perturbation makes the entire internal chart repetitive. -/
theorem Joint.repetitive (hj : Joint r x i) (hr : R < r) (hx : T x ≤ r) :
    IsRepetitive (sample x i r) := by
  intro c H _
  obtain ⟨U, ho, hn, hs⟩ := hj.open_shifts (H + ‖c‖)
  apply (relativelyDense_internal ho hn).mono
  rintro _ ⟨b, hb, rfl, hu⟩ z hz
  have hn : ‖z‖ ≤ H + ‖c‖ := by linarith [norm_sub_norm_le z c]
  have hm (a : Label) (ha : weight a = 0) (he : internal a = z) :
      z ∈ sample x i r ↔ z + internal b ∈ sample x i r := by
    have hw : weight (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
    rw [← he, ← internal_add, internal_mem_sample_iff hr hx i ha,
      internal_mem_sample_iff hr hx i hw, endpoint_add]
    exact hs _ hu _ ha (by rwa [he])
  constructor
  · rintro h
    obtain ⟨a, ha, he, hh⟩ := h
    exact (hm a ha he.symm).mp ⟨a, ha, he, hh⟩
  · intro h
    obtain ⟨a, ha, he, hh⟩ := h
    exact (hm (a - b) (by rw [map_sub, ha, hb, sub_zero])
      (by rw [internal_sub, ← he, add_sub_cancel_right])).mpr ⟨a, ha, he, hh⟩

/-- A finite test from a bounded set forces any shift back into that set
to be as small as prescribed. -/
theorem finite_test_shift {S : Set ℂ} (hs : S.Nonempty) (hb : Bornology.IsBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F ⊆ S, F.Finite ∧ F.Nonempty ∧ ∀ v : ℂ, (∀ z ∈ F, z + v ∈ S) → ‖v‖ < ε := by
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  let K := closedBall (0 : ℂ) (B + B) \ ball 0 ε
  let U (z : ℂ) := {v : ℂ | z + v ∉ closure S}
  have hk : IsCompact K := (isCompact_closedBall ..).diff isOpen_ball
  have ho (z : ℂ) (_ : z ∈ S) : IsOpen (U z) :=
    isClosed_closure.isOpen_compl.preimage (continuous_const.add continuous_id)
  have hc : K ⊆ ⋃ z ∈ S, U z := by
    intro v hv
    by_contra h
    have hsub : S ⊆ (fun z ↦ z + v) ⁻¹' closure S := by
      intro z hz
      by_contra hn
      exact h (mem_iUnion₂.mpr ⟨z, hz, hn⟩)
    have hclosed := closure_minimal hsub
      (isClosed_closure.preimage (continuous_id.add continuous_const))
    have he := shift_eq_zero hs.closure hb.closure (v := v) fun _ hz ↦ hclosed hz
    exact hv.2 (he.symm ▸ mem_ball_self hε)
  obtain ⟨F, hF, hf, hcover⟩ := hk.elim_finite_subcover_image ho hc
  obtain ⟨y, hy⟩ := hs
  refine ⟨insert y F, insert_subset hy hF, hf.insert _, ⟨_, mem_insert ..⟩, fun v hv ↦ ?_⟩
  have hle := (norm_sub_le (y + v) y).trans
    (add_le_add (hB _ (hv y (mem_insert ..))) (hB _ hy))
  rw [add_sub_cancel_left] at hle
  by_contra hn
  have hvk : v ∈ K := ⟨by simpa using hle, by simpa using hn⟩
  obtain ⟨z, hz, hu⟩ := mem_iUnion₂.mp (hcover hvk)
  exact hu (subset_closure (hv _ (mem_insert_of_mem _ hz)))

/-- At failure of the perturbation test, some finite list of occupied points
has exactly one occurrence, even without testing any absent points. -/
theorem unique_positive_pattern (hr : R < r) (hx : T x ≤ r) (hj : ¬ Joint r x i) :
    ∃ P ⊆ sample x i r, P.Finite ∧ P.Nonempty ∧
      ∀ t : ℂ, (∀ u ∈ P, u + t ∈ sample x i r) → t = 0 := by
  let C := {a : Label | weight a = 0 ∧ T (endpoint x i a) = r}
  have hC : C.Finite := finite_contacts hr hx i
  have hd := (hC.image (endpoint x i)).sub (hC.image (endpoint x i))
  obtain ⟨δ, hδ, hsep⟩ := Metric.isOpen_iff.mp
    (hd.sdiff (t := {0})).isClosed.isOpen_compl 0 (by simp)
  unfold Joint at hj
  push Not at hj
  obtain ⟨ε, hε, hbad⟩ := hj
  obtain ⟨F, hs, hf, hn, hsmall⟩ := finite_test_shift (physical_nonempty hr hx i)
    (isBounded_physical hr hx i) (lt_min hε hδ)
  let A := {a : Label | weight a = 0 ∧ endpoint x i a ∈ F}
  have ha : A.Finite := by
    apply Set.Finite.of_finite_image (f := endpoint x i)
    · exact hf.subset (by rintro _ ⟨a, h, rfl⟩; exact h.2)
    · intro a ha b hb he
      apply eq_of_weight_proj (ha.1.trans hb.1.symm)
      rwa [endpoint, endpoint, add_right_inj, mul_right_inj' (by norm_num : (2 : ℂ) ≠ 0)] at he
  have hmem (a : Label) (h : a ∈ A ∪ C) : internal a ∈ sample x i r := by
    rcases h with ⟨hw, he⟩ | ⟨hw, he⟩
    · obtain ⟨_, _, -, hm⟩ := hs he
      exact ⟨a, hw, rfl, hm⟩
    · exact (internal_mem_sample_iff hr hx i hw).mpr he.le
  obtain ⟨z, hz⟩ := hn
  obtain ⟨a, hw, rfl, -⟩ := hs hz
  have h₀ : internal a ∈ internal '' (A ∪ C) := ⟨a, Or.inl ⟨hw, hz⟩, rfl⟩
  refine ⟨internal '' (A ∪ C), image_subset_iff.mpr hmem, (ha.union hC).image _,
    ⟨_, h₀⟩, fun t ht ↦ ?_⟩
  obtain ⟨c, hc, he, -⟩ := ht _ h₀
  let b := c - a
  have hb : weight b = 0 := by rw [show b = _ from rfl, map_sub, hc, hw, sub_zero]
  have hi : internal b = t := by rw [show b = _ from rfl, internal_sub, ← he, add_sub_cancel_left]
  have hshift (d : Label) (hd : weight d = 0) (h : d ∈ A ∪ C) :
      endpoint x i (d + b) ∈ orbit 5 5 r r x := by
    have hw' : weight (d + b) = 0 := by rw [map_add, hd, hb, add_zero]
    rw [endpoint_mem_orbit_iff hr hx i hw', ← internal_mem_sample_iff hr hx i hw',
      internal_add, hi]
    exact ht _ ⟨d, h, rfl⟩
  have hle : ‖2 * proj b‖ < min ε δ := by
    apply hsmall
    intro y hy
    obtain ⟨d, hd, rfl, -⟩ := hs hy
    exact ⟨d + b, by rw [map_add, hd, hb, add_zero], endpoint_add ..,
      by rw [← endpoint_add]; exact hshift d hd (Or.inl ⟨hd, hy⟩)⟩
  obtain ⟨hε', hδ'⟩ := lt_min_iff.mp hle
  obtain ⟨d, hd, htd, hfail⟩ := hbad _ hε'
  have hdC : d ∈ C := ⟨hd, htd⟩
  have hw' : weight (d + b) = 0 := by rw [map_add, hd, hb, add_zero]
  have hdb : d + b ∈ C := ⟨hw', le_antisymm
    ((endpoint_mem_orbit_iff hr hx i hw').mp (hshift d hd (Or.inr hdC)))
    (by rwa [endpoint_add])⟩
  have hp : 2 * proj b = 0 := by
    by_contra hn
    exact hsep (show 2 * proj b ∈ ball (0 : ℂ) δ by simpa using hδ')
      ⟨⟨_, ⟨_, hdb, rfl⟩, _, ⟨_, hdC, rfl⟩, by simp [endpoint_add]⟩, hn⟩
  rw [← hi, internal_eq_zero_iff_proj_eq_zero]
  exact (mul_eq_zero.mp hp).resolve_left (by norm_num)

/-- In the exceptional case one closed observation disk has no nonzero return. -/
theorem patchReturns_eq_singleton (hr : R < r) (hx : T x ≤ r) (hj : ¬ Joint r x i) :
    ∃ H ≥ (0 : ℝ), patchReturns (sample x i r) 0 H = {0} := by
  obtain ⟨P, hs, hf, hn, ht⟩ := unique_positive_pattern hr hx hj
  obtain ⟨B, hB⟩ := hf.isBounded.exists_norm_le
  obtain ⟨u, hu⟩ := hn
  refine ⟨B, (norm_nonneg _).trans (hB _ hu), ?_⟩
  ext t
  constructor
  · intro h
    exact ht t fun z hz ↦ (h z (by simpa using hB z hz)).mp (hs hz)
  · rintro (rfl : t = 0)
    exact fun _ _ ↦ by rw [add_zero]

/-- The simultaneous threshold test characterizes exact repetition. -/
theorem repetitive_iff_joint (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    IsRepetitive (sample x i r) ↔ Joint r x i := by
  refine ⟨fun h ↦ ?_, fun hj ↦ hj.repetitive hr hx⟩
  by_contra hj
  obtain ⟨H, hH, he⟩ := patchReturns_eq_singleton hr hx hj
  have hd := h 0 H hH
  rw [he] at hd
  obtain ⟨B, _, hb⟩ := hd
  obtain ⟨_, rfl, hle⟩ := hb ((B + 1 : ℝ) : ℂ)
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs] at hle
  linarith [le_abs_self (B + 1)]

end TDCSG.Walls.StarModel

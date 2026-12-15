/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModel
public import TDCSG.Walls.OrbitMeterWidth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Nearly longest chords and surviving pairs of fivefold probes -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel
open scoped Topology

namespace TDCSG.Physics.LensProjector

local notation "T" => seedThreshold 5
local notation "H" => strictSublevelClosure

/-- A weight-zero probe that survives an erasure in the internal plane. -/
def sampleOutside (E : Set ℂ) (a : Label) : Prop := weight a = 0 ∧ internal a ∉ E

/-- A chord of fixed displacement can be based in any open physical region
while keeping both endpoints inside one hole in the erasure. -/
theorem surviving_pair {E : Set ℂ} (hE : ¬ RelativelyDense E) {a : Label} (ha : weight a = 0)
    {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ b : Label, sampleOutside E b ∧ sampleOutside E (b + a) ∧ 2 * proj b ∈ U := by
  obtain ⟨B, hB, h⟩ := relativelyDense_internal ho hn
  have hhole : ∃ z, ∀ w ∈ E, B + ‖internal a‖ < ‖z - w‖ := by
    by_contra! hf
    exact hE ⟨B + ‖internal a‖, by positivity, hf⟩
  obtain ⟨z, hz⟩ := hhole
  obtain ⟨_, ⟨b, hb, rfl, hu⟩, hd⟩ := h z
  refine ⟨b, ⟨hb, fun he ↦ ?_⟩, ⟨by rw [map_add, hb, ha, zero_add], fun he ↦ ?_⟩, hu⟩
  · exact (hz _ he).not_ge (hd.trans (le_add_of_nonneg_right (norm_nonneg _)))
  · apply (hz _ he).not_ge
    rw [internal_add, ← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add_left hd _)

/-- Above the critical radius the extra points of the closed window are null. -/
theorem closed_ae_strict {r : ℝ} (hr : criticalRadius 5 < r) :
    closedSublevel r =ᵐ[volume] H r := by
  have hf : (closedSublevel r \ H r).Finite := by
    apply (TDCSG.Walls.FiniteCut.finite_minima hr).subset
    rintro x ⟨hx, hn⟩
    refine ⟨le_of_not_gt fun he ↦ hn (subset_closure he), ?_⟩
    have hc : (H r)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hn
    exact mem_of_superset hc fun y hy ↦
      (show T x ≤ r from hx).trans (le_of_not_gt fun he ↦ hy (subset_closure he))
  have hs : ∀ᵐ x ∂volume, x ∉ closedSublevel r \ H r := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hf.measure_zero volume
  filter_upwards [hs] with x hx
  exact ⟨fun hm ↦ by_contra fun hn ↦ hx ⟨hm, hn⟩,
    fun hm ↦ strictSublevelClosure_subset_closedSublevel r hm⟩

/-- The midpoint offsets accepted at both ends of a chord of half-vector `p`. -/
def lens (r : ℝ) (p : ℂ) : Set ℂ := {x | x - p ∈ H r ∧ x + p ∈ H r}

theorem compact_lens (r : ℝ) (p : ℂ) : IsCompact (lens r p) :=
  ((Homeomorph.subRight p).isCompact_preimage.mpr (isCompact_strictSublevelClosure r)).inter_right
    ((isCompact_strictSublevelClosure r).isClosed.preimage (continuous_id.add continuous_const))

private theorem volume_lens_pos {r : ℝ} {p : ℂ} (hp : T p < r) : 0 < volume (lens r p) := by
  let U := {x | T (x - p) < r ∧ T (x + p) < r}
  have ho : IsOpen U :=
    (isOpen_lt (continuous_threshold.comp (continuous_id.sub continuous_const))
      continuous_const).inter
      (isOpen_lt (continuous_threshold.comp (continuous_id.add continuous_const)) continuous_const)
  have hn : (0 : ℂ) ∈ U := by simp [U, hp]
  exact (ho.measure_pos volume ⟨0, hn⟩).trans_le (measure_mono
    fun _ hx ↦ ⟨subset_closure hx.1, subset_closure hx.2⟩)

private theorem lens_empty {r : ℝ} {p : ℂ} (hp : diam (H r) < 2 * ‖p‖) :
    lens r p = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx, hy⟩
  have hd := dist_le_diam_of_mem (isBounded_strictSublevelClosure r) hy hx
  rw [dist_eq_norm, show x + p - (x - p) = 2 * p by ring, norm_mul, Complex.norm_two] at hd
  exact hp.not_ge hd

private theorem thin_lens {r δ : ℝ} {m p : ℂ}
    (hm : IsMaxOn (fun z : ℂ ↦ ‖z‖) (H r) m) (hδ : 0 < δ)
    (hp : ‖m‖ ^ 2 < ‖p‖ ^ 2 + δ ^ 2) : lens r p ⊆ ball 0 δ := by
  rintro x ⟨hx, hy⟩
  rw [mem_ball, dist_zero_right]
  have hx' : ‖x - p‖ ^ 2 ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm hx) _
  have hy' : ‖x + p‖ ^ 2 ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm hy) _
  nlinarith [parallelogram_law_with_norm ℂ x p]

private theorem distant_label {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty) (L : ℝ) :
    ∃ a : Label, weight a = 0 ∧ L < ‖internal a‖ ∧ proj a ∈ U := by
  have h : IsOpen ((fun z : ℂ ↦ z / 2) ⁻¹' U) := ho.preimage (by fun_prop)
  obtain ⟨u, hu⟩ := hn
  obtain ⟨B, _, hB⟩ := relativelyDense_internal h ⟨2 * u, by simpa using hu⟩
  let v : ℂ := ((L + B + 1 : ℝ) : ℂ)
  obtain ⟨_, ⟨a, ha, rfl, hmem⟩, hdist⟩ := hB v
  have hv : L + B + 1 ≤ ‖v‖ := by
    rw [show v = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  exact ⟨a, ha, by linarith [norm_sub_norm_le v (internal a)], by simpa using hmem⟩

/-- The half-vector is chosen on the physical label lattice. The target lens
is small with positive area, while all smaller sectors have empty lenses. -/
theorem exists_lens {ι : Type} [Finite ι] {r : ι → ℝ}
    (hr : ∀ i, criticalRadius 5 < r i) (i : ι) {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∃ a : Label, weight a = 0 ∧ L < ‖internal a‖ ∧
      lens (r i) (proj a) ⊆ ball 0 δ ∧ 0 < volume (lens (r i) (proj a)) ∧
      ∀ j, r j < r i → lens (r j) (proj a) = ∅ := by
  obtain ⟨m, hm, hmax⟩ := (isCompact_strictSublevelClosure (r i)).exists_isMaxOn
    ⟨0, zero_mem_strictSublevelClosure (hr i)⟩ continuous_norm.continuousOn
  have hd : diam (H (r i)) ≤ 2 * ‖m‖ := by
    refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hmax hx) (hmax hy))
  let J := {j // r j < r i}
  let U : Set ℂ := {p | ‖m‖ ^ 2 < ‖p‖ ^ 2 + δ ^ 2} ∩
    ⋂ j : J, {p | diam (H (r j.val)) < 2 * ‖p‖}
  have ho : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by fun_prop))
  have hmU : m ∈ U := by
    refine ⟨lt_add_of_pos_right _ (by positivity), mem_iInter.mpr fun j ↦ ?_⟩
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by have := j.property; positivity))
      ((diam_strictSublevelClosure_add_le (hr j.val) j.property).trans hd)
  obtain ⟨a, ha, hL, ⟨hp, hd'⟩, ht⟩ := distant_label
    (ho.inter (isOpen_lt continuous_threshold continuous_const))
    (mem_closure_iff.mp hm U ho hmU) L
  exact ⟨a, ha, hL, thin_lens hmax hδ hp, volume_lens_pos ht, fun j hj ↦
    lens_empty (mem_iInter.mp hd' ⟨j, hj⟩)⟩

end TDCSG.Physics.LensProjector

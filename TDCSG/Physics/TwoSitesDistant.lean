/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.TwoSites
public import TDCSG.Walls.StarModel

/-! # Two occupation probes at arbitrarily large internal separation -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel TDCSG.Physics.DiffuseWindow

namespace TDCSG.Physics.TwoSites

local notation "T" => seedThreshold 5

variable {r s : ℝ} {C : Code (pair r s)} {t : ℂ}

private theorem finite_boundary_exceptions (hr : criticalRadius 5 < r) :
    (closedSublevel r \ strictSublevelClosure r).Finite := by
  apply (TDCSG.Walls.FiniteCut.finite_minima hr).subset
  rintro x ⟨hx, hn⟩
  have hl : r ≤ T x := le_of_not_gt fun he ↦ hn (subset_closure he)
  refine ⟨hl, ?_⟩
  have hc : (strictSublevelClosure r)ᶜ ∈ nhds x := isClosed_closure.isOpen_compl.mem_nhds hn
  exact Filter.mem_of_superset hc fun y hy ↦
    (show T x ≤ r from hx).trans (le_of_not_gt fun he ↦ hy (subset_closure he))

private theorem finite_overlap_of_norm_gt
    (hr : criticalRadius 5 < r) {p z : ℂ}
    (hp : IsMaxOn (fun x : ℂ ↦ ‖x‖) (strictSublevelClosure r) p)
    (hz : 2 * ‖p‖ < ‖z‖) : (overlap r r z).Finite := by
  let F := closedSublevel r \ strictSublevelClosure r
  have hf : F.Finite := finite_boundary_exceptions hr
  refine (hf.union (hf.image fun x ↦ z - x)).subset ?_
  rintro x ⟨hx, hy⟩
  by_cases hX : x ∈ strictSublevelClosure r
  · by_cases hY : z - x ∈ strictSublevelClosure r
    · have he : x + (z - x) = z := by ring
      have hsum := norm_add_le x (z - x)
      rw [he] at hsum
      have hxle : ‖x‖ ≤ ‖p‖ := hp hX
      have hyle : ‖z - x‖ ≤ ‖p‖ := hp hY
      exact (show False by linarith).elim
    · exact Or.inr ⟨z - x, ⟨hy, hY⟩, sub_sub_cancel _ _⟩
  · exact Or.inl ⟨hx, hX⟩

private theorem overlap_volume_pos {x z : ℂ} (hr : T x < r) (hs : T (z - x) < s) :
    0 < volume.real (overlap r s z) := by
  let U := {y | T y < r ∧ T (z - y) < s}
  have ho : IsOpen U := (isOpen_lt continuous_threshold continuous_const).inter
    (isOpen_lt (continuous_threshold.comp (continuous_const.sub continuous_id)) continuous_const)
  have hsub : U ⊆ overlap r s z := fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
  have hpos := (ho.measure_pos volume ⟨x, hr, hs⟩).trans_le (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' (isCompact_overlap r s z).measure_lt_top.ne

private theorem strict_separation (hr : criticalRadius 5 < r) (hrs : r < s) :
    ∃ p ∈ strictSublevelClosure r,
      IsMaxOn (fun x : ℂ ↦ ‖x‖) (strictSublevelClosure r) p ∧
      ∃ x z : ℂ, T x < r ∧ T (z - x) < s ∧ 2 * ‖p‖ < ‖z‖ := by
  obtain ⟨p, hp, hpmax⟩ := (isCompact_strictSublevelClosure r).exists_isMaxOn
    ⟨0, zero_mem_strictSublevelClosure hr⟩ continuous_norm.continuousOn
  let w : ℂ := (↑(r - criticalRadius 5) : ℂ)
  have hw : w ∈ strictSublevelClosure r := by
    apply closedBall_subset_strictSublevelClosure hr (zero_mem_closedSublevel le_rfl)
    rw [mem_closedBall, dist_zero_right, show w = _ from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr)]
  have hpn : 0 < ‖p‖ := by
    have h : 0 < ‖w‖ := by
      rw [show w = _ from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr)]
      exact sub_pos.mpr hr
    exact h.trans_le (hpmax hw)
  obtain ⟨u, hru, hus⟩ := exists_between hrs
  let δ : ℝ := (u - r) / ‖p‖
  have hδ : 0 < δ := div_pos (sub_pos.mpr hru) hpn
  have hδp : δ * ‖p‖ = u - r := div_mul_cancel₀ _ hpn.ne'
  let z : ℂ := (↑(2 + δ : ℝ) : ℂ) * p
  have hzn : 2 * ‖p‖ < ‖z‖ := by
    rw [show z = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hzT : T (z - p) < s := by
    refine lt_of_le_of_lt (strictSublevelClosure_subset_closedSublevel u
      (strictSublevelClosure_thickening hru hp ?_)) hus
    have he : z - p - p = (δ : ℂ) * p := by push_cast [z]; ring
    rw [mem_closedBall, dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ, hδp]
  let U := {y | T (z - y) < s}
  have hU : IsOpen U :=
    isOpen_lt (continuous_threshold.comp (continuous_const.sub continuous_id)) continuous_const
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff.mp hp U hU hzT
  exact ⟨p, hp, hpmax, x, z, hx, hxU, hzn⟩

/-- At any distinct radii of the swapped code, a weight-zero second site
can lie arbitrarily far away internally. Its joint occupation with the
origin has positive probability only on the true logical basis state. -/
theorem exists_distant_exclusion (h : Swapped C t) (hrs : r < s) (H : ℝ) :
    ∃ a : Label, weight a = 0 ∧ H < ‖internal a‖ ∧
      joint C (2 * proj a) false = 0 ∧ 0 < joint C (2 * proj a) true := by
  have hr : criticalRadius 5 < r := C.above false
  obtain ⟨p, _, hpmax, x, z, hx, hzT, hzn⟩ := strict_separation hr hrs
  let U := {v : ℂ | 2 * ‖p‖ < ‖v‖ ∧ T (v - x) < s}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (continuous_threshold.comp (continuous_id.sub continuous_const)) continuous_const)
  obtain ⟨B, _, hB⟩ := relativelyDense_internal hU ⟨z, hzn, hzT⟩
  let v : ℂ := ((H + B + 1 : ℝ) : ℂ)
  obtain ⟨_, ⟨a, ha, rfl, hmem⟩, hdist⟩ := hB v
  have hv : H + B + 1 ≤ ‖v‖ := by
    rw [show v = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  refine ⟨a, ha, by linarith [norm_sub_norm_le v (internal a)], ?_, ?_⟩
  · rw [joint_eq h hrs.le, show pair r s false = r from rfl]
    simp only [Measure.real, (finite_overlap_of_norm_gt hr hpmax hmem.1).measure_zero volume,
      ENNReal.toReal_zero, zero_div]
  · rw [joint_eq h hrs.le, show pair r s true = s from rfl]
    exact div_pos (overlap_volume_pos hx hmem.2)
      (add_pos (area_pos hr) (area_pos (C.above true)))

end TDCSG.Physics.TwoSites

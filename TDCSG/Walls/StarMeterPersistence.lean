/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarMeterCrop

/-!
# Which squared distances recur with bounded gaps?

An occurrence far from the finitely many threshold contacts has both
ends strict. Conversely a single strict placement gives bounded gaps
in every chart at that radius.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter

namespace TDCSG.Walls.StarMeter

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- The first sites of pairs with a given squared distance have bounded gaps. -/
def persistent (S : Set ℂ) : Set ℝ :=
  {d | RelativelyDense {u ∈ S | ∃ v ∈ S, d = ‖u - v‖ ^ 2}}

variable {r s d : ℝ} {x y : ℂ} {i j : Fin 5} {S : Set ℂ}

theorem persistent_subset : persistent S ⊆ lengths S := by
  rintro d ⟨_, -, h⟩
  obtain ⟨u, ⟨hu, hv⟩, -⟩ := h 0
  exact ⟨u, hu, hv⟩

theorem endpoint_diff (x : ℂ) (i : Fin 5) (a b : Label) :
    endpoint x i b + 2 * proj (a - b) = endpoint x i a := by
  rw [← endpoint_add, add_sub_cancel]

/-- A squared distance in the chart gives a physical displacement with both ends accepted. -/
theorem placement (hx : T x ≤ r) (hd : d ∈ lengths (sample x i r)) :
    ∃ a : Label, weight a = 0 ∧ d = ‖internal a‖ ^ 2 ∧
      ∃ p : ℂ, T p ≤ r ∧ T (p + 2 * proj a) ≤ r := by
  obtain ⟨_, ⟨a, ha, rfl, hm⟩, _, ⟨b, hb, rfl, hn⟩, rfl⟩ := hd
  have hs := closure_orbit_subset_closedSublevel
    ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hx)
  exact ⟨a - b, by rw [map_sub, ha, hb, sub_zero], by rw [internal_sub],
    endpoint x i b, hs (subset_closure hn), by rw [endpoint_diff]; exact hs (subset_closure hm)⟩

private theorem strict_far (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    ∃ B : ℝ, ∀ u ∈ sample x i r, B < ‖u‖ →
      ∃ a : Label, weight a = 0 ∧ u = internal a ∧ T (endpoint x i a) < r := by
  obtain ⟨B, hB⟩ := ((finite_contacts hr hx i).image internal).isBounded.exists_norm_le
  refine ⟨B, ?_⟩
  rintro _ ⟨a, ha, rfl, hm⟩ hu
  exact ⟨a, ha, rfl, ((endpoint_mem_orbit_iff hr hx i ha).mp hm).lt_of_ne fun he ↦
    hu.not_ge (hB _ ⟨a, ⟨ha, he⟩, rfl⟩)⟩

/-- The persistent spectrum depends only on the radius and is determined by strict pairs. -/
theorem mem_persistent_iff (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    d ∈ persistent (sample x i r) ↔ ∃ a : Label, weight a = 0 ∧ d = ‖internal a‖ ^ 2 ∧
      ∃ p : ℂ, T p < r ∧ T (p + 2 * proj a) < r := by
  constructor
  · rintro ⟨H, -, h⟩
    obtain ⟨B, hB⟩ := strict_far hr hx i
    let z : ℂ := ((B + H + d + 1 : ℝ) : ℂ)
    obtain ⟨u, ⟨hu, v, hv, he⟩, hz⟩ := h z
    have hle : B + H + d + 1 ≤ ‖z‖ := by
      rw [show z = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    have hfar : B + ‖u - v‖ < ‖u‖ := by
      nlinarith [norm_sub_norm_le z u, sq_nonneg (‖u - v‖ - 1 / 2)]
    obtain ⟨a, ha, rfl, ha'⟩ := hB u hu (by linarith [norm_nonneg (u - v)])
    obtain ⟨b, hb, rfl, hb'⟩ := hB v hv (by linarith [norm_sub_norm_le (internal a) v])
    exact ⟨a - b, by rw [map_sub, ha, hb, sub_zero], by rwa [internal_sub],
      endpoint x i b, hb', by rwa [endpoint_diff]⟩
  · rintro ⟨a, ha, rfl, p, hp, hq⟩
    let U := {v : ℂ | T v < r ∧ T (v + 2 * proj a) < r}
    have ho : IsOpen U := (isOpen_lt continuous_threshold continuous_const).inter
      (isOpen_lt (continuous_threshold.comp (continuous_id.add continuous_const)) continuous_const)
    apply (relativelyDense_chart x i ho ⟨p, hp, hq⟩).mono
    rintro _ ⟨b, hb, rfl, hb', hba⟩
    have hw : weight (b + a) = 0 := by rw [map_add, hb, ha, add_zero]
    refine ⟨(internal_mem_sample_iff hr hx i hb).mpr (show T _ < r from hb').le,
      internal (b + a), (internal_mem_sample_iff hr hx i hw).mpr ?_, ?_⟩
    · rw [endpoint_add]
      exact (show T _ < r from hba).le
    · rw [norm_sub_rev, internal_add, add_sub_cancel_left]

/-- Even lengths occurring only at contacts become persistent at every larger radius. -/
theorem lengths_subset_persistent (hrs : r < s) (hx : T x ≤ r) (hy : T y ≤ s)
    (i j : Fin 5) : lengths (sample x i r) ⊆ persistent (sample y j s) := by
  intro d hd
  have hr : R ≤ r := ((isLeast_seedThreshold five_radii).2 (mem_range_self x)).trans hx
  obtain ⟨a, ha, he, p, hp, hq⟩ := placement hx hd
  exact (mem_persistent_iff (hr.trans_lt hrs) hy j).mpr
    ⟨a, ha, he, p, hp.trans_lt hrs, hq.trans_lt hrs⟩

end TDCSG.Walls.StarMeter

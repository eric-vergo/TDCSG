/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarMeterGap

/-!
# Finite internal observations

Every bounded observation stays fixed through some right neighbourhood
of the radius. In the other direction, increasing the observation radius
lets us approximate arbitrary physical targets with reciprocal error.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter
open scoped ComplexConjugate

namespace TDCSG.Walls.StarMeter

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- Squared distances with zero included for every nonempty sample.
The observer keeps neither directions nor multiplicities. -/
def lengths (S : Set ℂ) : Set ℝ :=
  {d | ∃ u ∈ S, ∃ v ∈ S, d = ‖u - v‖ ^ 2}

variable {r s N d : ℝ} {x y : ℂ} {i j : Fin 5} {S U : Set ℂ}

theorem lengths_mono (h : S ⊆ U) : lengths S ⊆ lengths U := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, h hu, v, h hv, rfl⟩

theorem lengths_nonempty (h : S.Nonempty) : (lengths S).Nonempty := by
  obtain ⟨u, hu⟩ := h
  exact ⟨_, u, hu, u, hu, rfl⟩

theorem lengths_finite (h : S.Finite) : (lengths S).Finite := by
  apply ((h.prod h).image (fun p ↦ ‖p.1 - p.2‖ ^ 2)).subset
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

private def visible (x : ℂ) (i : Fin 5) (r : ℝ) (z : ℂ) (N : ℝ) : Set Label :=
  {a | weight a = 0 ∧ T (endpoint x i a) ≤ r ∧ internal a ∈ closedBall z N}

private theorem finite_visible (x : ℂ) (i : Fin 5) (r : ℝ) (z : ℂ) (N : ℝ) :
    (visible x i r z N).Finite := by
  apply (finite_window 0 (r + 2 + ‖endpoint x i 0‖) (N + ‖z‖)).subset
  rintro a ⟨ha, ht, hm⟩
  refine ⟨ha, proj_bound (v := 0) (by simp) (by simpa using ht), ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hm
  linarith [norm_sub_norm_le (internal a) z]

private theorem crop_eq (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (z : ℂ) (N : ℝ) :
    sample x i r ∩ closedBall z N = internal '' visible x i r z N := by
  ext u
  constructor
  · rintro ⟨⟨a, ha, rfl, hm⟩, hz⟩
    exact ⟨a, ⟨ha, (endpoint_mem_orbit_iff hr hx i ha).mp hm, hz⟩, rfl⟩
  · rintro ⟨a, ⟨ha, ht, hz⟩, rfl⟩
    exact ⟨(internal_mem_sample_iff hr hx i ha).mpr ht, hz⟩

theorem crop_finite (hx : T x ≤ r) (i : Fin 5) (z : ℂ) (N : ℝ) :
    (sample x i r ∩ closedBall z N).Finite := by
  apply ((finite_visible x i r z N).image internal).subset
  rintro _ ⟨⟨a, ha, rfl, hm⟩, hz⟩
  have hs := closure_orbit_subset_closedSublevel
    ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hx)
  exact ⟨a, ⟨ha, hs (subset_closure hm), hz⟩, rfl⟩

/-- A single finite crop cannot recover the exact radius, even with all coordinates. -/
theorem crop_constant_right (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (z : ℂ) (N : ℝ) :
    ∃ s > r, ∀ t ∈ Icc r s, sample x i t ∩ closedBall z N = sample x i r ∩ closedBall z N := by
  let F := (T ∘ endpoint x i) '' visible x i (r + 1) z N
  have hf : F.Finite := (finite_visible ..).image _
  have hm : r + 1 ∈ insert (r + 1) (F ∩ Ioi r) := mem_insert ..
  obtain ⟨u, hu, hmin⟩ := ((hf.inter_of_left (Ioi r)).insert (r + 1)).isCompact.exists_isLeast
    ⟨_, hm⟩
  have hru : r < u := by
    rcases hu with rfl | h
    · exact lt_add_one _
    · exact h.2
  obtain ⟨s, hrs, hsu⟩ := exists_between hru
  refine ⟨s, hrs, fun t ht ↦ ?_⟩
  rw [crop_eq (hr.trans_le ht.1) (hx.trans ht.1), crop_eq hr hx]
  congr 1
  refine Subset.antisymm ?_ (fun _ h ↦ ⟨h.1, h.2.1.trans ht.1, h.2.2⟩)
  rintro a ⟨ha, hat, hz⟩
  refine ⟨ha, le_of_not_gt fun h ↦ ?_, hz⟩
  have hau := hat.trans_lt (ht.2.trans_lt hsu)
  exact hau.not_ge (hmin (mem_insert_of_mem _ ⟨⟨a, ⟨ha, hau.le.trans (hmin hm), hz⟩, rfl⟩, h⟩))

/-- Uniform rounding for arbitrary centres in both planes. -/
theorem rounding :
    ∃ A > (0 : ℝ), ∀ N : ℝ, 1 ≤ N → ∀ p z : ℂ, ∃ a : Label, weight a = 0 ∧
      ‖p - 2 * proj a‖ ≤ A / N ∧ ‖z - internal a‖ ≤ N := by
  obtain ⟨B, hB, hbase⟩ := depth_rounding_pair zero_lt_one
  obtain ⟨D, hD, hround⟩ := depth_rounding
  refine ⟨2 * (B + D), by positivity, fun N hN p z ↦ ?_⟩
  obtain ⟨a, ha, hi, hp⟩ := hbase (2 * conj z) p
  obtain ⟨b, hb, hb₁, hb₂⟩ := exchange a
  rw [← hb₁] at hp
  rw [← mul_sub, norm_mul, Complex.norm_two, ← Complex.norm_conj, map_sub,
    starRingEnd_self_apply, ← hb₂] at hi
  have hN' : 0 < N := by linarith
  rcases le_total N 2 with h | h
  · refine ⟨b, hb.trans ha, hp.trans ?_, by linarith⟩
    rw [le_div_iff₀ hN']
    nlinarith
  obtain ⟨c, hc, hp', hi'⟩ := hround (N / 2) (by linarith) (p - 2 * proj b)
  refine ⟨b + c, by rw [map_add, hb, ha, hc, add_zero], ?_, ?_⟩
  · rw [map_add, mul_add, ← sub_sub]
    refine hp'.trans ?_
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hN'.le
  · rw [internal_add, ← sub_sub]
    rw [norm_mul, Complex.norm_two] at hi'
    exact (norm_sub_le ..).trans (by linarith)

end TDCSG.Walls.StarMeter

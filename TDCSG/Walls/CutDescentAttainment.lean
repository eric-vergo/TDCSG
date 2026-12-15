/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescentBounds
public import TDCSG.Walls.FiniteCut
import TDCSG.Continuation.AttainmentTen

/-!
# Fivefold attainment and uniform budgets

A prescribed motion between infinite closed components can be implemented at
the given radius whenever it is above critical. At a positive endpoint price
a common finite budget for both orientations exists exactly off criticality.
-/

public section

open Metric Set TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Continuation
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {x y : ℂ} {g : ℂ → ℂ} {r t : ℝ}

private theorem five_nonempty_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

/-- A global word whose endpoints have infinite orbits above criticality can be
replaced by a word for the same affine map, active at the given radius. -/
theorem active_of_infinite_orbits_five (hr : R < r) (hg : ∃ w, globalWord 5 w = g)
    (hx : (orbit 5 5 r r x).Infinite) (hy : (orbit 5 5 r r (g x)).Infinite) :
    Active 5 r g x := by
  let δ := (r - R) / 4
  have near {z : ℂ} (hz : (orbit 5 5 r r z).Infinite) :
      ∃ a ∈ orbit 5 5 r r z, ‖a‖ ≤ δ := by
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp (zero_mem_closure_orbit_five hr hz)
      δ (by unfold δ; linarith)
    exact ⟨a, ha, by simpa using hd.le⟩
  refine active_of_descent (by decide) ?_ hg (near hx) (near hy)
  intro w z hz hw
  obtain ⟨s, hs, ha⟩ := strict_of_small_orbits (show 3 * δ < r - R by unfold δ; linarith)
    ⟨w, rfl⟩ ⟨z, mem_strictOrbit_self .., hz⟩ ⟨_, mem_strictOrbit_self .., hw⟩
  exact ha.mono hs.le

/-- Even for a prescribed motion, the price is at most the larger seed threshold.
The inequality also holds when both thresholds are critical. -/
theorem radius_le_max_seedThreshold_five (hg : ∃ w, globalWord 5 w = g) (x : ℂ) :
    radius 5 g x ≤ ENNReal.ofReal (max (T x) (T (g x))) := by
  have hm : R ≤ max (T x) (T (g x)) :=
    ((isLeast_seedThreshold five_nonempty_radii).2 (mem_range_self x)).trans (le_max_left _ _)
  have hR := one_le_criticalRadius five_nonempty_radii
  refine (radius_le_iff ((zero_le_one.trans hR).trans hm)).mpr fun r hr ↦
    active_of_infinite_orbits_five (hm.trans_lt hr) hg ?_ ?_
  · exact (infinite_orbit_iff_seedThreshold_le five_nonempty_radii).mpr
      ((max_lt_iff.mp hr).1.le)
  · exact (infinite_orbit_iff_seedThreshold_le five_nonempty_radii).mpr
      ((max_lt_iff.mp hr).2.le)

/-- Closed comparison for all fivefold affine motions at any noncritical radius. -/
theorem active_iff_radius_le_five (hr : 0 ≤ r) (hne : r ≠ R) :
    Active 5 r g x ↔ radius 5 g x ≤ ENNReal.ofReal r := by
  refine ⟨Active.radius_le, fun h ↦ ?_⟩
  by_cases hx : (orbit 5 5 r r x).Finite
  · exact active_of_radius_le_of_finite hr hx h
  by_cases hy : (orbit 5 5 r r (g x)).Finite
  · exact active_of_radius_le_of_target_finite hr hy h
  have hR := criticalRadius_le (infinite_GG_of_infinite_orbit (not_finite.mp hx))
  exact active_of_infinite_orbits_five (lt_of_le_of_ne hR hne.symm)
    (radius_lt_top_iff.mp (h.trans_lt ENNReal.ofReal_lt_top)) (not_finite.mp hx)
    (not_finite.mp hy)

/-- A prescribed motion attains its cost unless that cost is the critical radius. -/
theorem exists_wordCost_eq_five (hr : 0 ≤ r) (hne : r ≠ R)
    (he : radius 5 g x = ENNReal.ofReal r) :
    ∃ w, globalWord 5 w = g ∧ wordCost 5 w x = r :=
  (active_iff_attained hr he).mp ((active_iff_radius_le_five hr hne).mpr he.le)

/-- Closed comparison for endpoint prices away from the critical radius. -/
theorem mem_orbit_iff_endpoint_le_five (hr : 0 ≤ r) (hne : r ≠ R) :
    y ∈ orbit 5 5 r r x ↔ (disks 5).endpoint x y ≤ ENNReal.ofReal r := by
  refine ⟨endpoint_le_of_mem (by decide) hr, fun he ↦ ?_⟩
  by_contra h
  obtain ⟨hx, hy⟩ := infinite_both_of_missed (by decide)
    ((endpoint_le_iff (by decide) hr).mp he) h
  have hR := criticalRadius_le (infinite_GG_of_infinite_orbit hx)
  obtain ⟨w, hw, -⟩ := (disks 5).endpoint_lt_iff.mp (he.trans_lt ENNReal.ofReal_lt_top)
  rw [run_disks] at hw
  subst y
  exact h (active_of_infinite_orbits_five (lt_of_le_of_ne hR hne.symm) ⟨w, rfl⟩ hx hy).mem_orbit

/-- A single finite budget works at every endpoint price at least `t`, uniformly
over both endpoints. -/
theorem exists_uniform_certified_five (ht : R < t) :
    ∃ N : ℕ, ∀ r : ℝ, t ≤ r → Certified 5 r N := by
  obtain ⟨N, h⟩ := exists_uniform_bound_five ht
  refine ⟨N, fun r hr x y he ↦ ?_⟩
  have hR := ht.trans_le hr
  have hp : 0 < R := zero_lt_one.trans_le (one_le_criticalRadius five_nonempty_radii)
  have hr' := hp.trans hR
  refine ⟨(mem_orbit_iff_attained (by decide) hr'.le he).mp
    ((mem_orbit_iff_endpoint_le_five hr'.le hR.ne').mpr he.le), ?_⟩
  have hx : R ≤ T x := (isLeast_seedThreshold five_nonempty_radii).2 (mem_range_self x)
  have hb := exact_five x y (he.trans_lt ENNReal.ofReal_lt_top)
  rw [iSup_either five_nonempty_radii, min_eq_left_iff, he,
    ENNReal.ofReal_le_ofReal_iff (hp.le.trans (hx.trans (le_max_left _ _)))] at hb
  rcases le_max_iff.mp hb with hx' | hy'
  · obtain ⟨hf, hn⟩ := (h r hr x).2 hx'
    exact .inl (within_of_small (by decide) hr' he hf hn)
  · obtain ⟨hf, hn⟩ := (h r hr y).2 hy'
    exact .inr (within_of_small (by decide) hr' (((disks 5).endpoint_comm _ _).trans he) hf hn)

/-- Among positive radii the critical radius is the only one without a finite
budget for exact endpoint certification. -/
theorem exists_certified_five_iff (hr : 0 < r) :
    (∃ N : ℕ, Certified 5 r N) ↔ r ≠ R := by
  constructor
  · rintro ⟨N, h⟩ rfl
    obtain ⟨x, -, y, -, he, -, -, hh⟩ := critical_split
    have hf := (h x y he).2.imp (fun h ↦ ((within_iff (by decide) hr).mp h).1)
      (fun h ↦ ((within_iff (by decide) hr).mp h).1)
    exact (lt_irrefl _) ((hh _ hr).mp hf)
  intro hne
  rcases hne.lt_or_gt with h | h
  · let _ := finite_GG_of_lt_criticalRadius h
    refine ⟨Nat.card (GG 5 5 r r), fun x y he ↦ ⟨(mem_orbit_iff_attained (by decide)
      hr.le he).mp ((mem_orbit_iff_endpoint_le_five hr.le hne).mpr he.le), .inl ?_⟩⟩
    obtain ⟨hf, hb⟩ := encard_le_coe_iff_finite_ncard_le.mp
      ((encard_le_encard (strictOrbit_subset_orbit 5 r x)).trans (encard_orbit_le_card 5 5 r r x))
    exact within_of_small (by decide) hr he hf hb
  obtain ⟨N, hN⟩ := exists_uniform_certified_five h
  exact ⟨N, hN r le_rfl⟩

/-- The fivefold seed threshold is the infimum of the cost of a word together
with the radius needed to activate its translated copy of the critical orbit. -/
theorem seedThreshold_eq_iInf_five (x : ℂ) :
    T x = ⨅ w : List Letter, max ((disks 5).price w x) (R + ‖globalWord 5 w x‖) :=
  exact_five_iff_seedThreshold_eq_iInf.mp exact_five x

/-- Above the minimum, words realizing the threshold land arbitrarily close to zero. -/
theorem exists_price_eq_seedThreshold_five (hx : R < T x) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, (disks 5).price w x = T x ∧ ‖globalWord 5 w x‖ < ε := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
    (zero_mem_closure_orbit_five hx (infinite_orbit_seedThreshold five_nonempty_radii x))
    _ (lt_min hε (sub_pos.mpr hx))
  rw [dist_zero_left, lt_min_iff] at hd
  obtain ⟨_, ⟨w, rfl, hw⟩, rfl⟩ := (mem_orbit_iff_active (by decide)).mp hy
  have hp := (zero_le_one.trans (one_le_criticalRadius five_nonempty_radii)).trans hx.le
  exact ⟨w, ((wordCost_le_iff hp).mpr hw).antisymm
    ((le_max_iff.mp (seedThreshold_le_max_price_radius_norm w)).resolve_right
      (by linarith [hd.2])), hd.1⟩

end TDCSG.Walls.FiniteCut

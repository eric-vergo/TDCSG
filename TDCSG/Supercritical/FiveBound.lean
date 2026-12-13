/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Equality
import TDCSG.Supercritical.DescentAngle
import TDCSG.CriticalRadius.SeedThreshold

/-!
# The origin bound for orders at least five

After descent to the open core, at most two more powers of generators reach the closed
unit ball about zero. For equal orders the stability estimate for the seed threshold then
gives universal infinitude from infinitude at zero with one unit of radial slack.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {p c d : ℂ} {S : Set ℂ}

private theorem toward (hn : 5 ≤ n) (hA : MapsTo (diskRotation n c r) S S)
    (hp : p ∈ S) (hpc : dist p c ≤ r) (z : ℂ) :
    ∃ q ∈ S, dist q z ^ 2 ≤ dist z c ^ 2 + dist p c ^ 2 - 3 / 2 * dist p c * dist z c := by
  obtain ⟨k, hk⟩ := exists_nearest_power_cos (by omega : 3 ≤ n) (z - c) (p - c)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / (n : ℝ) by positivity)
    (show π / 5 ≤ π by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn))
  rw [Real.cos_pi_div_five] at hc
  have hcos : 3 / 4 ≤ Real.cos (π / n) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  refine ⟨_, hA.iterate k hp, ?_⟩
  rw [iterate_diskRotation_of_mem (mem_closedBall.mpr hpc), iterate_rotation, dist_comm,
    dist_eq_norm, ← sub_sub, dist_eq_norm, dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ ‖p - c‖ * ‖z - c‖ by positivity)]

private theorem near_origin (hn : 5 ≤ n) (hr : 2 ≤ r) (hc : dist 0 c = 1)
    (hA : MapsTo (diskRotation n c r) S S) (hp : p ∈ S) (hpc : dist p c ≤ 3 / 2) :
    ∃ q ∈ S, ‖q‖ ≤ 1 := by
  obtain ⟨q, hq, he⟩ := toward hn hA hp (by linarith) 0
  rw [hc, dist_zero_right] at he
  exact ⟨q, hq, by nlinarith [dist_nonneg (x := p) (y := c)]⟩

private theorem core_to_unit (hm : 5 ≤ m) (hn : 5 ≤ n) (hr : 2 ≤ r)
    (hc : dist 0 c = 1) (hd : dist 0 d = 1) (hcd : dist d c = 2)
    (hA : MapsTo (diskRotation m c r) S S) (hB : MapsTo (diskRotation n d r) S S)
    (hp : p ∈ S) (hpc : dist p c < 2) : ∃ q ∈ S, ‖q‖ ≤ 1 := by
  rcases le_total (dist p c) (3 / 2) with h | h
  · exact near_origin hm hr hc hA hp h
  obtain ⟨q, hq, he⟩ := toward hm hA hp (hpc.le.trans hr) d
  rw [hcd] at he
  exact near_origin hn hr hd hB hq (by nlinarith)

/-- Every orbit in the closed union meets the unit ball about zero. -/
theorem orbit_meets_unit (hm : 5 ≤ m) (hn : 5 ≤ n) (hr : 2 ≤ r) (hp : p ∈ closedUnion r) :
    ∃ q ∈ orbit m n r r p, ‖q‖ ≤ 1 := by
  obtain ⟨z, hz, hz'⟩ := orbit_meets_core (m := m) (n := n) (by omega) (by omega) (by omega) hp
  have hc : dist 0 leftCenter = 1 := by simp [leftCenter]
  have hd : dist 0 rightCenter = 1 := by simp [rightCenter]
  have hcd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, leftCenter, rightCenter, ← two_mul]
  have hA : MapsTo (diskRotation m leftCenter r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hy ↦ apply_mem_orbit (permA_mem_GG m n r r) hy
  have hB : MapsTo (diskRotation n rightCenter r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hy ↦ apply_mem_orbit (permB_mem_GG m n r r) hy
  rcases hz' with h | h
  · exact core_to_unit hm hn hr hc hd hcd hA hB hz h
  · exact core_to_unit hn hm hr hd hc ((dist_comm _ _).trans hcd) hB hA hz h

/-- One extra unit of radius transports infinitude at zero to every seed. -/
theorem allInfinite_of_infinite_origin (hn : 5 ≤ n) (hr : 2 ≤ r)
    (h : (orbit n n (r - 1) (r - 1) 0).Infinite) :
    AllInfinite n n r (closedUnion r) := by
  refine ⟨⟨leftCenter, Or.inl (mem_closedBall_self (by linarith))⟩, fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hnorm⟩ := orbit_meets_unit hn hn hr hp
  rw [← CriticalRadius.orbit_eq_of_mem hq]
  have hle : r - 1 + dist 0 q ≤ r := by rw [dist_zero_left]; linarith
  exact (CriticalRadius.infinite_orbit_add_dist h q).mono (orbit_mono n n hle hle q)

/-- The fivefold supercritical radius lies within one unit of its first threshold. -/
theorem superRadius_five_le_criticalRadius_add_one : superRadius 5 5 ≤ criticalRadius 5 + 1 := by
  apply (allInfinite_closedUnion_iff (by unfold Admissible; decide)).mp
  have h := five_critical_coexistence.1
  apply allInfinite_of_infinite_origin (by decide) (by linarith [one_lt_of_infinite h])
  rwa [add_sub_cancel_right]

end TDCSG.Supercritical

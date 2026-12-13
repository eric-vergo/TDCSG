/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
import TDCSG.Supercritical.DescentAngle
import TDCSG.Supercritical.Obstructions
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Descent to the disks of radius two

Turning toward the opposite centre does not increase the radius outside the open core.
For orders at least four it decreases the squared radius by at least one. Alternating the
centres thus reaches the core in finitely many turns, even with one order equal to three.
For an interior seed the entire descent can use a smaller radius, so it reverses on orbit
closures as well.
-/

public section

open Complex Metric Set
open scoped Real Topology

namespace TDCSG.Supercritical

variable {m n : ℕ} {r s t : ℝ} {p q c d : ℂ}

private theorem turn {S : Set ℂ} (hm : 3 ≤ m) (hcd : dist d c = 2)
    (hA : MapsTo (diskRotation m c s) S S) (hp : p ∈ S) (hp' : dist p c ≤ s)
    (hpc : 2 ≤ dist p c) :
    ∃ q ∈ S, dist q d ≤ dist p c ∧ (m ≠ 3 → dist q d ^ 2 + 1 ≤ dist p c ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nearest_power_cos hm (d - c) (p - c)
  let q := (diskRotation m c s)^[k] p
  have he : dist q d ^ 2 ≤ 2 ^ 2 + dist p c ^ 2 - 2 * (dist p c * 2 * Real.cos (π / m)) := by
    unfold q
    rw [iterate_diskRotation_of_mem (mem_closedBall.mpr hp'), iterate_rotation, dist_comm,
      dist_eq_norm, ← sub_sub, dist_eq_norm]
    rw [dist_eq_norm] at hcd
    rwa [hcd] at hk
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / (m : ℝ) by positivity)
    (show π / 3 ≤ π by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm))
  rw [Real.cos_pi_div_three] at hc
  refine ⟨q, hA.iterate k hp, ?_, fun hm' ↦ ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hc (dist_nonneg (x := p) (y := c))]
  · have h4 : 4 ≤ m := by omega
    have hc' := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / (m : ℝ) by positivity)
      (show π / 4 ≤ π by linarith [Real.pi_pos])
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h4))
    rw [Real.cos_pi_div_four] at hc'
    have hlo : 5 / 8 ≤ Real.cos (π / m) :=
      le_trans (by nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num),
        Real.sqrt_nonneg 2]) hc'
    nlinarith [mul_le_mul_of_nonneg_left hlo (dist_nonneg (x := p) (y := c))]

private theorem descend {S : Set ℂ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3)
    (hcd : dist d c = 2) (hA : MapsTo (diskRotation m c s) S S)
    (hB : MapsTo (diskRotation n d s) S S) (hp : p ∈ S) (hp' : dist p c ≤ s) :
    ∃ q ∈ S, dist q c < 2 ∨ dist q d < 2 := by
  by_contra! h
  obtain ⟨N, hN⟩ := exists_nat_gt (dist p c ^ 2)
  induction N generalizing p with
  | zero => norm_num at hN; exact (sq_nonneg _).not_gt hN
  | succ N ih =>
    obtain ⟨q, hq, hqc, hqm⟩ := turn hm hcd hA hp hp' (h p hp).1
    obtain ⟨z, hz, hzd, hzn⟩ :=
      turn hn ((dist_comm _ _).trans hcd) hB hq (hqc.trans hp') (h q hq).2
    apply ih hz (hzd.trans (hqc.trans hp'))
    push_cast at hN
    rcases hmn with hm' | hn'
    · linarith [hqm hm', pow_le_pow_left₀ dist_nonneg hzd 2]
    · linarith [hzn hn', pow_le_pow_left₀ dist_nonneg hqc 2]

/-- Every orbit in a closed union reaches the open core, even at radius two. -/
theorem orbit_meets_core (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3)
    (hp : p ∈ closedUnion s) : ∃ q ∈ orbit m n s s p, q ∈ openUnion 2 := by
  have hcd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  have hA : MapsTo (diskRotation m leftCenter s) (orbit m n s s p) (orbit m n s s p) :=
    fun _ hy ↦ apply_mem_orbit (permA_mem_GG m n s s) hy
  have hB : MapsTo (diskRotation n rightCenter s) (orbit m n s s p) (orbit m n s s p) :=
    fun _ hy ↦ apply_mem_orbit (permB_mem_GG m n s s) hy
  rcases hp with hp | hp
  · exact descend hm hn hmn hcd hA hB (mem_orbit_self _ _ _ _ _) hp
  · obtain ⟨q, hq, h⟩ := descend hn hm hmn.symm ((dist_comm _ _).trans hcd)
      hB hA (mem_orbit_self _ _ _ _ _) (mem_closedBall.mp hp)
    exact ⟨q, hq, h.symm⟩

/-- A seed in the open union can descend to the open core by strictly interior moves. -/
theorem orbit_meets_openUnion (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3)
    (hp : p ∈ openUnion s) :
    ∃ t < s, ∃ q ∈ orbit m n t t p, q ∈ openUnion 2 := by
  rcases hp with hp | hp
  · exact ⟨dist p leftCenter, hp, orbit_meets_core hm hn hmn (.inl (mem_closedBall.mpr le_rfl))⟩
  · exact ⟨dist p rightCenter, hp, orbit_meets_core hm hn hmn (.inr (mem_closedBall.mpr le_rfl))⟩

/-- Every larger orbit from the union meets the prescribed smaller closed union. -/
theorem orbit_meets_closedUnion (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3)
    (hr : 2 ≤ r) (_hrs : r ≤ s) (hp : p ∈ closedUnion s) :
    ∃ q ∈ orbit m n s s p, q ∈ closedUnion r := by
  obtain ⟨q, hq, h⟩ := orbit_meets_core hm hn hmn hp
  exact ⟨q, hq, h.imp (fun h ↦ (mem_ball.mp h).le.trans hr)
    (fun h ↦ (mem_ball.mp h).le.trans hr)⟩

private theorem mapsTo_closure_of_lt {S : Set ℂ} (ht : t < s)
    (h : MapsTo (diskRotation m c s) S S) :
    MapsTo (diskRotation m c t) (closure S) (closure S) := by
  intro z hz
  by_cases hc : z ∈ closedBall c t
  · have hcs : z ∈ ball c s := (mem_closedBall.mp hc).trans_lt ht
    have hcont : ContinuousAt (diskRotation m c s) z := by
      apply (rotationIsometry m c).continuous.continuousAt.congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hcs] with y hy
      exact diskRotation_of_mem (ball_subset_closedBall hy)
    rw [diskRotation_of_mem hc, ← diskRotation_of_mem (ball_subset_closedBall hcs)]
    exact closure_mono h.image_subset (mem_closure_image hcont hz)
  · rwa [diskRotation_of_notMem hc]

/-- Smaller-radius orbits stay in an orbit closure through their starting point. -/
theorem orbit_subset_closure_of_lt (hm : m ≠ 0) (hn : n ≠ 0) (ht : t < s)
    (hq : q ∈ closure (orbit m n s s p)) :
    orbit m n t t q ⊆ closure (orbit m n s s p) := by
  apply orbit_subset hq
  · apply mem_preserving_of_mapsTo hm (iterate_genA_self hm t)
    exact mapsTo_closure_of_lt ht (fun _ hy ↦ apply_mem_orbit (permA_mem_GG m n s s) hy)
  · apply mem_preserving_of_mapsTo hn (iterate_genB_self hn t)
    exact mapsTo_closure_of_lt ht (fun _ hy ↦ apply_mem_orbit (permB_mem_GG m n s s) hy)

/-- Density in the open core propagates by reversing strict descents. -/
theorem denseOrbit_of_core (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3)
    (hs : 0 < s) (h : openUnion 2 ⊆ closure (orbit m n s s p)) : DenseOrbit m n s p := by
  apply (denseOrbit_iff_openUnion_subset hs).mpr
  intro x hx
  obtain ⟨t, ht, q, hq, hq'⟩ := orbit_meets_openUnion hm hn hmn hx
  have hsub := orbit_subset_closure_of_lt (by omega) (by omega) ht (h hq')
  rw [CriticalRadius.orbit_eq_of_mem hq] at hsub
  exact hsub (mem_orbit_self _ _ _ _ _)

private theorem closed_mono (hrs : r ≤ s) : closedUnion r ⊆ closedUnion s :=
  union_subset_union (closedBall_subset_closedBall hrs) (closedBall_subset_closedBall hrs)

/-- An orbit dense at radius at least two remains dense at all larger radii. -/
theorem DenseOrbit.mono_radius (h : DenseOrbit m n r p)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3) (hr : 2 ≤ r) (hrs : r ≤ s) :
    DenseOrbit m n s p :=
  denseOrbit_of_core hm hn hmn (by linarith) <|
    (openUnion_subset_closedUnion 2).trans <| (closed_mono hr).trans <|
      h.trans (closure_mono (orbit_mono m n hrs hrs p))

/-- Existence of a dense orbit passes to all larger radii above two. -/
theorem HasDense.mono_radius (h : HasDense m n r (closedUnion r))
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3) (hr : 2 ≤ r) (hrs : r ≤ s) :
    HasDense m n s (closedUnion s) := by
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, closed_mono hrs hp, hd.mono_radius hm hn hmn hr hrs⟩

/-- Universal infinitude passes to all larger radii above two. -/
theorem AllInfinite.mono_radius (h : AllInfinite m n r (closedUnion r))
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3) (hr : 2 ≤ r) (hrs : r ≤ s) :
    AllInfinite m n s (closedUnion s) := by
  refine ⟨h.1.mono (closed_mono hrs), fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := orbit_meets_closedUnion hm hn hmn hr hrs hp
  rw [← CriticalRadius.orbit_eq_of_mem hq]
  exact (h.2 q hq').mono (orbit_mono m n hrs hrs q)

/-- Universal density passes to all larger radii above two. -/
theorem AllDense.mono_radius (h : AllDense m n r (closedUnion r))
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3) (hr : 2 ≤ r) (hrs : r ≤ s) :
    AllDense m n s (closedUnion s) := by
  refine ⟨h.1.mono (closed_mono hrs), fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := orbit_meets_closedUnion hm hn hmn hr hrs hp
  rw [DenseOrbit, ← CriticalRadius.orbit_eq_of_mem hq]
  exact (h.2 q hq').mono_radius hm hn hmn hr hrs

/-- It suffices to approximate every core point from every core seed. -/
theorem allDense_of_core (hm : 3 ≤ m) (hn : 3 ≤ n) (hmn : m ≠ 3 ∨ n ≠ 3) (hs : 2 ≤ s)
    (h : ∀ x ∈ closedUnion 2, closedUnion 2 ⊆ closure (orbit m n s s x)) :
    AllDense m n s (closedUnion s) := by
  refine ⟨⟨leftCenter, .inl (mem_closedBall_self (by linarith))⟩, fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := orbit_meets_closedUnion hm hn hmn le_rfl hs hp
  rw [DenseOrbit, ← CriticalRadius.orbit_eq_of_mem hq]
  exact denseOrbit_of_core hm hn hmn (by linarith) <|
    (openUnion_subset_closedUnion 2).trans (h q hq')

end TDCSG.Supercritical

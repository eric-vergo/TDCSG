/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PenroseWindowCost
import all TDCSG.Physics.SingleSeedPenrose
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Which seeds and anchors carry both Penrose crops?

At a fixed radius the possible anchors are exactly the points of the closed
orbit whose own thresholds are strictly lower. The first path can require a
rim contact. All subsequent crop tests share a positive margin.
-/

@[expose] public section

open Filter Set Metric TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {x a y : ℂ} {r ε : ℝ}

private theorem radii_transport : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩

private theorem critical_le_threshold (x : ℂ) : R ≤ T x :=
  (isLeast_seedThreshold radii_transport).2 (mem_range_self x)

/-- Even without an explicit reachability assumption, full side lenses force
the anchor's own threshold to be strictly below the test radius. -/
theorem PenroseCropTransport.threshold_lt (hc : PenroseCropTransport r x a) : T a < r := by
  obtain ⟨k, -, hw⟩ := (hc R).exists
  have hw' : PenroseWindow r (R + 4) a (chordScale k) := hw
  have hb : R / 2 < R + 4 := by linarith [one_le_criticalRadius radii_transport]
  have hh := chordScale_ne_zero k
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hb) (norm_pos_iff.mpr hh))).trans_le
    (hw'.seedThreshold_add_le hb.le hh)

/-- From a centre with a strictly smaller threshold, the same activation radius
works for every crop and all its crossing tiles after sufficient deflation. -/
theorem penroseCropTransport_self (ha : T a < r) : PenroseCropTransport r a a := by
  intro L
  let B := max (L + 4) 0
  have small := (tendsto_chordScale.norm.const_mul B).eventually_lt_const
    (show B * ‖(0 : ℂ)‖ < r - T a by simpa using sub_pos.mpr ha)
  filter_upwards [small] with k hk
  obtain ⟨s, hs, hw⟩ := exists_cyclotomicWindow_lt (show T a + B * ‖chordScale k‖ < r by
    linarith)
  constructor
  · rintro m P ⟨z, i, j, hij, hv, rfl⟩ hP
    refine ⟨z, i, j, hij, rfl, fun p hp ↦ ?_⟩
    have hfit : ‖p‖ ≤ L + 4 := by
      simpa [mem_closedBall] using gridRhomb_subset_of_meets hP (subset_convexHull ℝ _ hp)
    have hl := hw p (Five.penroseSide_subset_adjoin m (hv hp))
    apply orbit_mono 5 5 hs.le hs.le a
    simpa using hl.step (p := 0) (by simp [B])
      (by simpa only [zero_add] using hfit.trans (le_max_left _ 0))
      (by simp [mem_orbit_self])
  · intro i f
    obtain ⟨w, hg, hv⟩ := hw.penroseWindow i f
    exact ⟨w, hg, fun p hp hp' ↦ (hv p (hp.trans (le_max_left ..))
      (hp'.trans (le_max_left ..))).mono hs.le⟩

/-- The vertex clause determines the seed orbit. Any two presentations of one
tile share an extreme point, including when the anchor is outside the tile. -/
theorem PenroseCropTransport.mem_orbit (hc : PenroseCropTransport r x a) :
    a ∈ orbit 5 5 r r x := by
  obtain ⟨P, hP, hz⟩ := (penroseSide_rhombTiling 0).covers 0
  have hL : (P ∩ closedBall 0 0).Nonempty := ⟨0, hz, by simp⟩
  have hcompact : IsCompact P := by
    obtain ⟨z, i, j, -, -, rfl⟩ := hP
    have hf : (rhombVertices z i j).Finite :=
      (((finite_singleton _).insert _).insert _).insert _
    exact hf.isCompact_convexHull ℝ
  obtain ⟨q, hq⟩ := hcompact.extremePoints_nonempty ⟨0, hz⟩
  obtain ⟨k, ⟨hk, -⟩, hk', -⟩ := ((hc 0).and (penroseCropTransport_self hc.threshold_lt 0)).exists
  obtain ⟨z, i, j, -, he, hv⟩ := hk 0 P hP hL
  obtain ⟨z', i', j', -, he', hv'⟩ := hk' 0 P hP hL
  have hx := hv q (extremePoints_convexHull_subset (he ▸ hq))
  have ha := hv' q (extremePoints_convexHull_subset (he' ▸ hq))
  rw [← orbit_eq_of_mem hx, orbit_eq_of_mem ha]
  exact mem_orbit_self ..

/-- Exact fixed-anchor test, including reachability of the anchor itself. -/
theorem penroseCropTransport_iff :
    PenroseCropTransport r x a ↔ a ∈ orbit 5 5 r r x ∧ T a < r := by
  refine ⟨fun hc ↦ ⟨hc.mem_orbit, hc.threshold_lt⟩, ?_⟩
  rintro ⟨ha, ht⟩
  unfold PenroseCropTransport
  rw [← orbit_eq_of_mem ha]
  exact penroseCropTransport_self ht

/-- A radius margin on the initial path as well as on the side words is
equivalent to strict reachability and the same strict test at the anchor. -/
theorem strict_penroseCropTransport_iff :
    (∃ s < r, PenroseCropTransport s x a) ↔ a ∈ strictOrbit 5 r x ∧ T a < r := by
  constructor
  · rintro ⟨s, hs, hc⟩
    exact ⟨⟨s, hs, hc.mem_orbit⟩, hc.threshold_lt.trans hs⟩
  rintro ⟨⟨t, ht, ha⟩, h⟩
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt ht h)
  exact ⟨s, hsr, penroseCropTransport_iff.mpr
    ⟨orbit_mono 5 5 (max_lt_iff.mp hs).1.le (max_lt_iff.mp hs).1.le x ha,
      (max_lt_iff.mp hs).2⟩⟩

/-- Every infinite closed orbit above criticality carries both prescribed crops
at arbitrarily small fixed anchors. Only the initial path may need the rim. -/
theorem exists_small_penroseCropTransport (hr : R < r) (hi : (orbit 5 5 r r x).Infinite)
    (hε : 0 < ε) : ∃ a ∈ orbit 5 5 r r x, ‖a‖ < ε ∧
      (∃ s < r, PenroseCropTransport s a a) ∧ PenroseCropTransport r x a := by
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp (zero_mem_closure_orbit_five hr hi)
    _ (lt_min hε (sub_pos.mpr hr))
  rw [dist_zero_left, lt_min_iff] at hd
  obtain ⟨s, hs, hc⟩ := penroseCropTransport_of_anchor (mem_strictOrbit_self 5 r a) hd.2
  exact ⟨a, ha, hd.1, ⟨s, hs, hc⟩, penroseCropTransport_iff.mpr
    ⟨ha, hc.threshold_lt.trans hs⟩⟩

/-- A seed carries the crops precisely when its closed orbit is infinite and the
radius is strictly above the fivefold critical value. -/
theorem exists_penroseCropTransport_iff :
    (∃ a ∈ orbit 5 5 r r x, PenroseCropTransport r x a) ↔ R < r ∧ T x ≤ r := by
  constructor
  · rintro ⟨a, ha, hc⟩
    refine ⟨(critical_le_threshold a).trans_lt hc.threshold_lt,
      (infinite_orbit_iff_seedThreshold_le radii_transport).mp ?_⟩
    rw [← orbit_eq_of_mem ha]
    exact (infinite_orbit_iff_seedThreshold_le radii_transport).mpr hc.threshold_lt.le
  rintro ⟨hr, ht⟩
  obtain ⟨a, ha, -, -, hc⟩ := exists_small_penroseCropTransport hr
    ((infinite_orbit_iff_seedThreshold_le radii_transport).mpr ht) zero_lt_one
  exact ⟨a, ha, hc⟩

/-- The anchor membership condition is redundant in the existential test. -/
theorem exists_anchor_iff :
    (∃ a, PenroseCropTransport r x a) ↔ R < r ∧ T x ≤ r := by
  rw [← exists_penroseCropTransport_iff]
  exact ⟨fun ⟨a, hc⟩ ↦ ⟨a, hc.mem_orbit, hc⟩, fun ⟨a, _, hc⟩ ↦ ⟨a, hc⟩⟩

/-- With a common strict margin from the original seed, the first threshold is
always excluded. -/
theorem exists_strict_penroseCropTransport_iff :
    (∃ s < r, ∃ a ∈ orbit 5 5 s s x, PenroseCropTransport s x a) ↔ T x < r := by
  constructor
  · rintro ⟨s, hs, hc⟩
    exact (exists_penroseCropTransport_iff.mp hc).2.trans_lt hs
  intro h
  obtain ⟨s, hs, hs'⟩ := exists_between h
  exact ⟨s, hs', exists_penroseCropTransport_iff.mpr
    ⟨(critical_le_threshold x).trans_lt hs, hs.le⟩⟩

/-- The seed threshold is also the infimum for transport. -/
theorem isGLB_penroseCropTransport (x : ℂ) :
    IsGLB {r : ℝ | ∃ a ∈ orbit 5 5 r r x, PenroseCropTransport r x a} (T x) := by
  refine ⟨fun _ hc ↦ (exists_penroseCropTransport_iff.mp hc).2,
    fun b hb ↦ le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_⟩
  obtain ⟨s, hs, hc⟩ := exists_strict_penroseCropTransport_iff.mpr ht
  exact (hb hc).trans hs.le

/-- The only obstruction to attaining the transport infimum is criticality. -/
theorem penroseCropTransport_at_threshold_iff :
    (∃ a ∈ orbit 5 5 (T x) (T x) x, PenroseCropTransport (T x) x a) ↔ R < T x := by
  rw [exists_penroseCropTransport_iff, and_iff_left le_rfl]

/-- At first transport every point reached strictly from the anchor has the
same first access price from the original seed. This includes the anchor. -/
theorem PenroseCropTransport.endpoint_eq (hc : PenroseCropTransport (T x) x a)
    (hy : y ∈ strictOrbit 5 (T x) a) :
    y ∉ strictOrbit 5 (T x) x ∧ (disks 5).endpoint x y = ENNReal.ofReal (T x) := by
  have hn : y ∉ strictOrbit 5 (T x) x := by
    intro h
    have ha : a ∈ strictOrbit 5 (T x) x := by
      rw [← strictOrbit_eq_of_mem h]
      exact mem_strictOrbit_comm.mp hy
    exact hc.threshold_lt.ne (seedThreshold_eq_of_mem_strictOrbit radii_transport ha)
  have hp : 0 < T x := zero_lt_one.trans_le
    ((one_le_criticalRadius radii_transport).trans (critical_le_threshold _))
  refine ⟨hn, endpoint_eq_of_mem (by decide) hp ?_ hn⟩
  rw [← orbit_eq_of_mem hc.mem_orbit]
  exact strictOrbit_subset_orbit _ _ _ hy

/-- Both limiting tilings, including all crossing tiles, share one access price
at every sufficiently deep scale of each bounded crop. -/
theorem PenroseCropTransport.corner_prices (hc : PenroseCropTransport (T x) x a) (L : ℝ) :
    ∀ᶠ k in atTop, ∀ m P, P ∈ rhombTiles (penroseSide m) → (P ∩ closedBall 0 L).Nonempty →
      ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ P = gridRhomb z i j ∧
        ∀ q ∈ rhombVertices z i j,
          (disks 5).endpoint x (a + chordScale k * q) = ENNReal.ofReal (T x) := by
  obtain ⟨s, hs, hs'⟩ := exists_between hc.threshold_lt
  filter_upwards [penroseCropTransport_self hs L] with k hk
  intro m P hP hL
  obtain ⟨z, i, j, hij, he, hv⟩ := hk.1 m P hP hL
  exact ⟨z, i, j, hij, he, fun q hq ↦ (hc.endpoint_eq ⟨s, hs', hv q hq⟩).2⟩

end TDCSG.Walls.FiniteCut

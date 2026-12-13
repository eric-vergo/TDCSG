/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundaryFreeOrbit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TDCSG.CriticalRadius.RayOrbitClosure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The threshold for almost everywhere separation by continuous invariants

Below the critical radius, almost every strict orbit is the zero set of a continuous
invariant. Above it, an open ball of seeds has uncountable strict orbit closure inside
the open disks. Every continuous invariant is constant on that relative closure, so
it cannot separate the seed from all other strict orbits.
-/

@[expose] public section

open Complex MeasureTheory Metric Set

namespace TDCSG.CriticalRadius

/-- The domain of the two open disk rotations. -/
noncomputable def openDiskUnion (r : ℝ) : Set ℂ := ball leftCenter r ∪ ball rightCenter r

/-- Continuous real-valued functions on the domain, constant along strict orbits, can
distinguish the given point from every point in a different strict orbit. -/
def IsSeparatedByContinuousInvariants (n : ℕ) (r : ℝ) (x : ℂ) : Prop :=
  ∀ y ∈ openDiskUnion r, y ∉ strictOrbit n r x → ∃ f : ℂ → ℝ,
    ContinuousOn f (openDiskUnion r) ∧
    (∀ z ∈ openDiskUnion r, ∀ w ∈ strictOrbit n r z, f w = f z) ∧ f x ≠ f y

variable {n : ℕ} {r : ℝ} {x : ℂ}

/-- Almost every full orbit avoids both boundary circles, since every boundary hit
pulls back to a circle centred at an algebraic point. -/
theorem ae_disjoint_orbit_diskBoundary (hn : n ≠ 0) (r : ℝ) :
    ∀ᵐ x ∂volume, Disjoint (orbit n n r r x) (diskBoundary r) := by
  have havoid : ∀ᵐ x ∂volume, ∀ a ∈ {z : ℂ | IsAlgebraic ℚ z}, x ∉ sphere a r := by
    apply (ae_ball_iff (Algebraic.countable ℚ ℂ)).mpr
    intro a _
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere volume a r
  filter_upwards [havoid] with x hx
  refine disjoint_left.mpr fun y hy hB ↦ ?_
  obtain ⟨a, ha, hya⟩ := mem_diskBoundary_iff.mp hB
  obtain ⟨d, hd, hxd⟩ :=
    exists_pullback_of_mem_orbit_sphere hn (isAlgebraic_of_mem_centers ha) hy hya
  exact hx d hd hxd

/-- A finite set admits a common positive tolerance for testing membership of either
closed disk. A point of the set close to an active point is itself active. -/
private theorem exists_disk_tolerance {S : Set ℂ} (hS : S.Finite) (r : ℝ) :
    ∃ ε > 0, ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ y ∈ S, ∀ z ∈ closedBall c r,
      dist z y < ε → y ∈ closedBall c r := by
  let C : Set ℂ := {leftCenter, rightCenter}
  have hC : C.Finite := (finite_singleton _).insert _
  let T := (S ×ˢ C) ∩ {u | r < dist u.1 u.2}
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨1, zero_lt_one, fun c hc y hy z _ _ ↦ mem_closedBall.mpr (le_of_not_gt ?_)⟩
    intro h
    exact notMem_empty (y, c) (hT ▸ (show (y, c) ∈ T from ⟨⟨hy, hc⟩, h⟩))
  · obtain ⟨u, hu, hmin⟩ := Set.exists_min_image T (fun u ↦ dist u.1 u.2)
      ((hS.prod hC).inter_of_left _) hT
    refine ⟨dist u.1 u.2 - r, sub_pos.mpr hu.2, fun c hc y hy z hz hzy ↦ ?_⟩
    refine mem_closedBall.mpr (le_of_not_gt fun hgt ↦ ?_)
    have hle : dist u.1 u.2 ≤ dist y c := hmin (y, c) ⟨⟨hy, hc⟩, hgt⟩
    rw [dist_comm] at hzy
    exact hle.not_gt ((dist_triangle y z c).trans_lt
      ((add_lt_add_of_lt_of_le hzy (mem_closedBall.mp hz)).trans_eq (sub_add_cancel _ _)))

/-- Every finite full orbit is the zero set of a continuous function invariant under
strict moves. Truncate the distance to the orbit at the common disk tolerance. -/
theorem exists_continuous_invariant_of_finite_orbit (hn : n ≠ 0)
    (hx : (orbit n n r r x).Finite) :
    ∃ f : ℂ → ℝ, Continuous f ∧ (∀ z, ∀ w ∈ strictOrbit n r z, f w = f z) ∧
      ∀ y, f y = 0 ↔ y ∈ orbit n n r r x := by
  let S := orbit n n r r x
  have hS : S.Nonempty := ⟨x, mem_orbit_self _ _ _ _ _⟩
  obtain ⟨ε, hε, htol⟩ := exists_disk_tolerance hx r
  let f (z : ℂ) := min ε (infDist z S)
  have hrot {c z : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hz : z ∈ closedBall c r) : f (rotation n c z) ≤ f z := by
    rcases le_or_gt ε (infDist z S) with hle | hlt
    · exact le_min (min_le_left _ _) ((min_le_left _ _).trans hle)
    obtain ⟨y, hy, he⟩ := hx.isCompact.exists_infDist_eq_dist hS z
    have hyc := htol c hc y hy z hz (he ▸ hlt)
    have hy' : rotation n c y ∈ S := by
      have hmem := apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc) hy
      rwa [diskPerm_apply, diskRotation_of_mem hyc] at hmem
    have hd : dist (rotation n c z) (rotation n c y) = dist z y :=
      (rotationIsometry n c).dist_eq z y
    exact min_le_min_left ε ((infDist_le_dist_of_mem hy').trans_eq (hd.trans he.symm))
  have hmono {z w : ℂ} (hw : w ∈ strictOrbit n r z) : f w ≤ f z := by
    obtain ⟨s, hs, hw⟩ := hw
    let T := {u | f u ≤ f z}
    have hmap {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
        MapsTo (diskPerm n c s) T T := by
      intro u hu
      rw [diskPerm_apply]
      by_cases h : u ∈ closedBall c s
      · rw [diskRotation_of_mem h]
        exact (hrot hc (closedBall_subset_closedBall hs.le h)).trans hu
      · rwa [diskRotation_of_notMem h]
    exact orbit_subset (S := T) (show f z ≤ f z from le_rfl)
      (mem_preserving_of_mapsTo hn (iterate_genA_self hn s) (hmap (by simp)))
      (mem_preserving_of_mapsTo hn (iterate_genB_self hn s) (hmap (by simp))) hw
  refine ⟨f, continuous_const.min (continuous_infDist_pt S),
    fun _ _ hw ↦ le_antisymm (hmono hw) (hmono (mem_strictOrbit_comm.mp hw)), fun y ↦ ?_⟩
  constructor
  · intro hy
    by_contra h
    exact (lt_min hε ((hx.isClosed.notMem_iff_infDist_pos hS).mp h)).ne' hy
  · intro hy
    exact (min_eq_right (infDist_zero_of_mem hy ▸ hε.le)).trans (infDist_zero_of_mem hy)

/-- Every strict orbit is a subset of a countable full orbit. -/
theorem countable_strictOrbit (hn : n ≠ 0) (r : ℝ) (x : ℂ) : (strictOrbit n r x).Countable :=
  (countable_physical_orbit hn r x).mono (strictOrbit_subset_orbit n r x)

/-- At a separated point, every limit of its strict orbit inside the domain already lies in
that orbit. -/
theorem IsSeparatedByContinuousInvariants.closure_inter_subset
    (h : IsSeparatedByContinuousInvariants n r x) (hx : x ∈ openDiskUnion r) :
    closure (strictOrbit n r x) ∩ openDiskUnion r ⊆ strictOrbit n r x := by
  rintro y ⟨hy, hy'⟩
  by_contra hxy
  obtain ⟨f, hf, hinv, hne⟩ := h y hy' hxy
  have hopen : IsOpen (openDiskUnion r) := isOpen_ball.union isOpen_ball
  have hsub : f '' strictOrbit n r x ⊆ {f x} := image_subset_iff.mpr (hinv x hx)
  have hmem := mem_closure_image (hf.continuousAt (hopen.mem_nhds hy')) hy
  exact hne (mem_singleton_iff.mp (closure_minimal hsub isClosed_singleton hmem)).symm

/-- At a point whose full orbit avoids the boundary, finiteness of the strict orbit is
equivalent to separation from every other orbit by continuous invariants. -/
theorem finite_strictOrbit_iff_separatedByContinuousInvariants (hn : n ≠ 0)
    (hdisj : Disjoint (orbit n n r r x) (diskBoundary r)) (hx : x ∈ openDiskUnion r) :
    (strictOrbit n r x).Finite ↔ IsSeparatedByContinuousInvariants n r x := by
  have he := strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hdisj
  rw [he]
  constructor
  · intro hfin
    obtain ⟨f, hf, hinv, hzero⟩ := exists_continuous_invariant_of_finite_orbit hn hfin
    refine fun y _ hy ↦ ⟨f, hf.continuousOn, fun z _ ↦ hinv z, ?_⟩
    rw [he] at hy
    rw [(hzero x).mpr (mem_orbit_self _ _ _ _ _)]
    exact Ne.symm ((hzero y).not.mpr hy)
  · intro hsep
    by_contra hinf
    have hc := (countable_strictOrbit hn r x).mono (hsep.closure_inter_subset hx)
    rw [he] at hc
    exact not_countable_orbitClosure_inter_open_disks hn hinf hc

/-- For every radius the strict orbit is finite exactly at the points separated by
continuous invariants, up to a set of planar measure zero. -/
theorem ae_finite_strictOrbit_iff_separatedByContinuousInvariants (hn : n ≠ 0) (r : ℝ) :
    ∀ᵐ x ∂volume, x ∈ openDiskUnion r →
      ((strictOrbit n r x).Finite ↔ IsSeparatedByContinuousInvariants n r x) := by
  filter_upwards [ae_disjoint_orbit_diskBoundary hn r] with x hx
  exact finite_strictOrbit_iff_separatedByContinuousInvariants hn hx

/-- Below the critical radius, continuous invariants separate almost every point from all
other strict orbits. -/
theorem ae_separatedByContinuousInvariants (hn : n ≠ 0) (hr : r < criticalRadius n) :
    ∀ᵐ x ∂volume, x ∈ openDiskUnion r → IsSeparatedByContinuousInvariants n r x := by
  let : Finite (GG n n r r) := finite_GG_of_lt_criticalRadius hr
  filter_upwards [ae_finite_strictOrbit_iff_separatedByContinuousInvariants hn r] with x hx
  have hfin := (encard_le_coe_iff_finite_ncard_le.mp (encard_orbit_le_card n n r r x)).1
  exact fun h ↦ (hx h).mp (hfin.subset (strictOrbit_subset_orbit n r x))

/-- Above the critical radius, separation fails throughout a ball of radius equal to the
excess over the critical radius. -/
theorem exists_ball_not_separatedByContinuousInvariants (hn : (infiniteRadii n).Nonempty)
    (hr : criticalRadius n < r) :
    ∃ z : ℂ, ∀ x ∈ ball z (r - criticalRadius n),
      x ∈ openDiskUnion r ∧ ¬ IsSeparatedByContinuousInvariants n r x := by
  obtain ⟨z, hz⟩ := exists_ball_uncountable_strictOrbitClosure hn hr
  refine ⟨z, fun x hx ↦ ?_⟩
  obtain ⟨hmem, hunc⟩ := hz x hx
  exact ⟨hmem, fun h ↦ hunc ((countable_strictOrbit (order_ne_zero_of_nonempty hn) r x).mono
    (h.closure_inter_subset hmem))⟩

/-- Continuous invariants cannot separate almost every point above the critical radius. -/
theorem not_ae_separatedByContinuousInvariants (hn : (infiniteRadii n).Nonempty)
    (hr : criticalRadius n < r) :
    ¬ ∀ᵐ x ∂volume, x ∈ openDiskUnion r → IsSeparatedByContinuousInvariants n r x := by
  obtain ⟨z, hz⟩ := exists_ball_not_separatedByContinuousInvariants hn hr
  intro h
  refine (measure_ball_pos volume z (sub_pos.mpr hr)).ne' (measure_mono_null ?_ (ae_iff.mp h))
  exact fun x hx hsep ↦ (hz x hx).2 (hsep (hz x hx).1)

/-- The critical radius is the supremum of the positive radii at which continuous
invariants on the open disks separate almost every point from every other strict orbit. -/
theorem criticalRadius_eq_sSup_separation (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n = sSup {r : ℝ | 0 < r ∧
      ∀ᵐ x ∂volume, x ∈ openDiskUnion r → IsSeparatedByContinuousInvariants n r x} := by
  let S := {r : ℝ | 0 < r ∧
    ∀ᵐ x ∂volume, x ∈ openDiskUnion r → IsSeparatedByContinuousInvariants n r x}
  have hpos := zero_lt_one.trans_le (one_le_criticalRadius hn)
  have hsub : Ioo 0 (criticalRadius n) ⊆ S := fun _ hr ↦
    ⟨hr.1, ae_separatedByContinuousInvariants (order_ne_zero_of_nonempty hn) hr.2⟩
  have hub : ∀ r ∈ S, r ≤ criticalRadius n :=
    fun _ hr ↦ le_of_not_gt fun h ↦ not_ae_separatedByContinuousInvariants hn h hr.2
  have hne := nonempty_Ioo.mpr hpos
  exact le_antisymm ((csSup_Ioo hpos).symm.trans_le
    (csSup_le_csSup ⟨_, hub⟩ hne hsub)) (csSup_le (hne.mono hsub) hub)

/-- At the critical radius uncountably many seeds with boundary-free infinite orbits
fail separation. This leaves their planar measure undecided. -/
theorem uncountable_not_separatedByContinuousInvariants_criticalRadius
    (hn : (infiniteRadii n).Nonempty) :
    let r := criticalRadius n
    ¬ {x | x ∈ openDiskUnion r ∧ Disjoint (orbit n n r r x) (diskBoundary r) ∧
      (strictOrbit n r x).Infinite ∧ ¬ IsSeparatedByContinuousInvariants n r x}.Countable := by
  intro r hcount
  have hn₀ := order_ne_zero_of_nonempty hn
  refine uncountable_infinite_orbit_disjoint_diskBoundary (criticalRadius_mem_infiniteRadii hn)
    (hcount.mono fun x hx ↦ ?_)
  have hO : (strictOrbit n r x).Infinite := by
    rw [strictOrbit_eq_orbit_of_disjoint_diskBoundary hn₀ hx.2]
    exact hx.1
  have hmem : x ∈ openDiskUnion r := by
    by_contra h
    refine hO ((finite_singleton x).subset ?_)
    rintro _ ⟨s, hs, _, hg, rfl⟩
    exact mem_singleton_iff.mpr (apply_eq_of_notMem_diskUnion hg fun hx' ↦
      h (union_subset_union (closedBall_subset_ball hs) (closedBall_subset_ball hs) hx'))
  exact ⟨hmem, hx.2, hO, fun h ↦
    hO ((finite_strictOrbit_iff_separatedByContinuousInvariants hn₀ hx.2 hmem).mpr h)⟩

end TDCSG.CriticalRadius

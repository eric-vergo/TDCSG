/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Thresholds

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import TDCSG.BoundaryContact
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Supercritical.DescentAngle

/-!
# Changing the seed domain

An infinite orbit visits the overlap infinitely often, hence meets it away from the
two simultaneous boundary contacts. This transfers the existential properties.
Universal density transfers too, since a single dense orbit forces all orbits to be
infinite. For universal infinitude, a nearest turn reaches the overlap at radii
at least two.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {p : ℂ} {r : ℝ}

theorem overlap_eq_empty (hr : r < 1) : overlap r = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro z ⟨hl, hb⟩
  have hd : dist leftCenter rightCenter = 2 := by
    rw [dist_comm]
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  linarith [dist_triangle_left leftCenter rightCenter z, mem_closedBall.mp hl,
    mem_closedBall.mp hb, dist_comm z leftCenter, dist_comm z rightCenter]

theorem overlap_one : overlap 1 = {0} := by
  refine Subset.antisymm (fun _ h ↦ eq_zero_of_dist_le_one h.1 h.2) ?_
  simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter]

/-- Disjoint and tangent disks give none of the four properties on the overlap. -/
theorem overlap_obstructions_of_le_one (hr : r ≤ 1) (m n : ℕ) :
    ¬ HasInfinite m n r (overlap r) ∧ ¬ AllInfinite m n r (overlap r) ∧
    ¬ HasDense m n r (overlap r) ∧ ¬ AllDense m n r (overlap r) := by
  have hi : ¬ HasInfinite m n r (overlap r) := by
    rintro ⟨p, _, h⟩
    exact h (finite_orbit_of_le_one m n hr hr p)
  have hd : ¬ HasDense m n r (overlap r) := by
    rcases hr.eq_or_lt with h | h
    · exact fun h' ↦ hi (h'.hasInfinite (by linarith))
    · rw [overlap_eq_empty h]
      simp [HasDense]
  exact ⟨hi, fun ⟨⟨p, hp⟩, h⟩ ↦ hi ⟨p, hp, h p hp⟩,
    hd, fun ⟨⟨p, hp⟩, h⟩ ↦ hd ⟨p, hp, h p hp⟩⟩

/-- Between changes of centre an orbit lies on a single finite rotation cycle. -/
theorem infinite_inter_overlap (hp : (orbit m n r r p).Infinite) :
    (orbit m n r r p ∩ overlap r).Infinite := by
  intro hf
  let T := insert p (orbit m n r r p ∩ overlap r)
  let A := ⋃ q ∈ T, rotOrbit m leftCenter q
  let B := ⋃ q ∈ T, rotOrbit n rightCenter q
  let S := orbit m n r r p ∩ ({p} ∪ (leftDisk r ∩ A) ∪ (rightDisk r ∩ B))
  have ht : T.Finite := hf.insert _
  have ha : A.Finite := ht.biUnion (fun _ _ ↦ finite_rotOrbit _ _ _)
  have hb : B.Finite := ht.biUnion (fun _ _ ↦ finite_rotOrbit _ _ _)
  have hs : S.Finite := (((finite_singleton p).union
    (ha.inter_of_right _)).union (hb.inter_of_right _)).inter_of_right _
  apply hp
  refine hs.subset (orbit_subset ⟨mem_orbit_self _ _ _ _ _, .inl (.inl rfl)⟩ ?_ ?_)
  · apply diskPerm_mem_preserving_of_finite hs
    rintro x ⟨hx, hx'⟩ hxl
    have hxa : x ∈ A := by
      rcases hx' with (rfl | h) | h
      · exact mem_iUnion₂.mpr ⟨_, mem_insert _ _, mem_rotOrbit_self _ _ _⟩
      · exact h.2
      · exact mem_iUnion₂.mpr ⟨x, .inr ⟨hx, hxl, h.1⟩, mem_rotOrbit_self _ _ _⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxa
    have hy := apply_mem_orbit (permA_mem_GG m n r r) hx
    rw [permA_apply, genA, diskRotation_of_mem hxl] at hy
    exact ⟨hy, .inl (.inr ⟨mem_closedBall.mpr ((dist_rotation _ _ _).trans_le hxl),
      mem_iUnion₂.mpr ⟨q, hq, rotation_mem_rotOrbit hxq⟩⟩)⟩
  · apply diskPerm_mem_preserving_of_finite hs
    rintro x ⟨hx, hx'⟩ hxr
    have hxb : x ∈ B := by
      rcases hx' with (rfl | h) | h
      · exact mem_iUnion₂.mpr ⟨_, mem_insert _ _, mem_rotOrbit_self _ _ _⟩
      · exact mem_iUnion₂.mpr ⟨x, .inr ⟨hx, h.1, hxr⟩, mem_rotOrbit_self _ _ _⟩
      · exact h.2
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxb
    have hy := apply_mem_orbit (permB_mem_GG m n r r) hx
    rw [permB_apply, genB, diskRotation_of_mem hxr] at hy
    exact ⟨hy, .inr ⟨mem_closedBall.mpr ((dist_rotation _ _ _).trans_le hxr),
      mem_iUnion₂.mpr ⟨q, hq, rotation_mem_rotOrbit hxq⟩⟩⟩

/-- The intersection of the two boundary circles is finite. -/
theorem finite_corners (r : ℝ) :
    (sphere leftCenter r ∩ sphere rightCenter r).Finite := by
  rcases (sphere leftCenter r ∩ sphere rightCenter r).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]; exact finite_empty
  have coord {x : ℂ} (hx : x ∈ sphere leftCenter r ∩ sphere rightCenter r) :
      x.re = 0 ∧ x.im ^ 2 = r ^ 2 - 1 := by
    have hl := congrArg (fun t : ℝ ↦ t ^ 2) (mem_sphere.mp hx.1)
    have hb := congrArg (fun t : ℝ ↦ t ^ 2) (mem_sphere.mp hx.2)
    simp only [dist_eq_norm, Complex.sq_norm, normSq_apply, leftCenter, rightCenter,
      sub_re, sub_im, one_re, one_im,
      neg_re, neg_im] at hl hb
    have he : x.re = 0 := by nlinarith
    exact ⟨he, by rw [he] at hl; nlinarith⟩
  refine ((finite_singleton (-z)).insert z).subset fun x hx ↦ ?_
  obtain ⟨hx₁, hx₂⟩ := coord hx
  obtain ⟨hz₁, hz₂⟩ := coord hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx₂.trans hz₂.symm) with h | h
  · exact .inl (Complex.ext (hx₁.trans hz₁.symm) h)
  · exact .inr (Complex.ext (by simp [hx₁, hz₁]) (by simp [h]))

/-- Every infinite orbit meets both seed domains simultaneously. -/
theorem exists_mem_overlap_openUnion (hp : (orbit m n r r p).Infinite) :
    ∃ q ∈ orbit m n r r p, q ∈ overlap r ∩ openUnion r := by
  by_contra! h
  apply infinite_inter_overlap hp
  refine (finite_corners r).subset ?_
  rintro x ⟨hx, hl, hb⟩
  have hn : x ∉ openUnion r := fun hu ↦ h x hx ⟨⟨hl, hb⟩, hu⟩
  exact ⟨mem_sphere.mpr ((mem_closedBall.mp hl).antisymm
    (le_of_not_gt fun h ↦ hn (.inl (mem_ball.mpr h)))),
    mem_sphere.mpr ((mem_closedBall.mp hb).antisymm
      (le_of_not_gt fun h ↦ hn (.inr (mem_ball.mpr h))))⟩

variable {D : Set ℂ}

private theorem hasInfinite_iff (hsub : D ⊆ closedUnion r)
    (hcore : overlap r ∩ openUnion r ⊆ D) :
    HasInfinite m n r D ↔ HasInfinite m n r (closedUnion r) := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hsub hx, h⟩, ?_⟩
  rintro ⟨x, _, h⟩
  obtain ⟨y, hy, hy'⟩ := exists_mem_overlap_openUnion h
  exact ⟨y, hcore hy', by rwa [CriticalRadius.orbit_eq_of_mem hy]⟩

theorem hasInfinite_openUnion_iff_closedUnion :
    HasInfinite m n r (openUnion r) ↔ HasInfinite m n r (closedUnion r) :=
  hasInfinite_iff (openUnion_subset_closedUnion r) inter_subset_right

theorem hasInfinite_overlap_iff_closedUnion :
    HasInfinite m n r (overlap r) ↔ HasInfinite m n r (closedUnion r) :=
  hasInfinite_iff (overlap_subset_closedUnion r) inter_subset_left

private theorem hasDense_iff (hr : 0 < r) (hsub : D ⊆ closedUnion r)
    (hcore : overlap r ∩ openUnion r ⊆ D) :
    HasDense m n r D ↔ HasDense m n r (closedUnion r) := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hsub hx, h⟩, ?_⟩
  rintro ⟨x, _, h⟩
  obtain ⟨y, hy, hy'⟩ := exists_mem_overlap_openUnion (h.infinite hr)
  exact ⟨y, hcore hy', by rwa [DenseOrbit, CriticalRadius.orbit_eq_of_mem hy]⟩

theorem hasDense_openUnion_iff_closedUnion (hr : 0 < r) :
    HasDense m n r (openUnion r) ↔ HasDense m n r (closedUnion r) :=
  hasDense_iff hr (openUnion_subset_closedUnion r) inter_subset_right

theorem hasDense_overlap_iff_closedUnion (hr : 0 < r) :
    HasDense m n r (overlap r) ↔ HasDense m n r (closedUnion r) :=
  hasDense_iff hr (overlap_subset_closedUnion r) inter_subset_left

private theorem allDense_iff (hr : 0 < r) (hsub : D ⊆ closedUnion r)
    (hcore : overlap r ∩ openUnion r ⊆ D) :
    AllDense m n r D ↔ AllDense m n r (closedUnion r) := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    have hall := (show HasDense m n r D from ⟨x, hx, h x hx⟩).allInfinite hr
    refine ⟨hall.1, fun p hp ↦ ?_⟩
    obtain ⟨y, hy, hy'⟩ := exists_mem_overlap_openUnion (hall.2 p hp)
    rw [DenseOrbit, ← CriticalRadius.orbit_eq_of_mem hy]
    exact h y (hcore hy')
  · rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨y, _, hy⟩ := exists_mem_overlap_openUnion ((h x hx).infinite hr)
    exact ⟨⟨y, hcore hy⟩, fun z hz ↦ h z (hsub hz)⟩

theorem allDense_openUnion_iff_closedUnion (hr : 0 < r) :
    AllDense m n r (openUnion r) ↔ AllDense m n r (closedUnion r) :=
  allDense_iff hr (openUnion_subset_closedUnion r) inter_subset_right

theorem allDense_overlap_iff_closedUnion (hr : 0 < r) :
    AllDense m n r (overlap r) ↔ AllDense m n r (closedUnion r) :=
  allDense_iff hr (overlap_subset_closedUnion r) inter_subset_left

private theorem turn_into_overlap {S : Set ℂ} {c d : ℂ} (hm : 3 ≤ m) (hr : 2 ≤ r)
    (hd : dist d c = 2) (h : MapsTo (diskRotation m c r) S S)
    (hp : p ∈ S) (hc : p ∈ closedBall c r) :
    ∃ q ∈ S, q ∈ closedBall c r ∩ closedBall d r := by
  obtain ⟨k, hk⟩ := exists_nearest_power hm (d - c) (p - c)
  refine ⟨_, h.iterate k hp, (mapsTo_diskRotation m c r).iterate k hc, mem_closedBall.mpr ?_⟩
  rw [iterate_diskRotation_of_mem hc, iterate_rotation, dist_comm, dist_eq_norm, ← sub_sub]
  rw [dist_eq_norm] at hd
  rw [hd] at hk
  have hb := mem_closedBall.mp hc
  rw [dist_eq_norm] at hb
  rcases le_total ‖p - c‖ 2 with hpc | hpc
  · nlinarith [norm_nonneg (p - c)]
  · nlinarith

/-- When the disk centres are covered, one block of turns suffices to reach the overlap. -/
theorem orbit_meets_overlap (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 2 ≤ r) (hp : p ∈ closedUnion r) :
    ∃ q ∈ orbit m n r r p, q ∈ overlap r := by
  have hd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  have hA : MapsTo (genA m r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hx ↦ apply_mem_orbit (permA_mem_GG m n r r) hx
  have hB : MapsTo (genB n r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hx ↦ apply_mem_orbit (permB_mem_GG m n r r) hx
  rcases hp with hp | hp
  · exact turn_into_overlap hm hr hd hA (mem_orbit_self _ _ _ _ _) hp
  · obtain ⟨q, hq, hl, hb⟩ := turn_into_overlap hn hr ((dist_comm _ _).trans hd) hB
      (mem_orbit_self _ _ _ _ _) hp
    exact ⟨q, hq, hb, hl⟩

theorem allInfinite_overlap_iff_closedUnion (h : Admissible m n) (hr : 2 ≤ r) :
    AllInfinite m n r (overlap r) ↔ AllInfinite m n r (closedUnion r) := by
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨hne.mono (overlap_subset_closedUnion r), fun p hp ↦ ?_⟩
    obtain ⟨q, hq, hq'⟩ := orbit_meets_overlap h.left_le h.right_le hr hp
    rw [← CriticalRadius.orbit_eq_of_mem hq]
    exact hall q hq'
  · rintro ⟨⟨p, hp⟩, hall⟩
    obtain ⟨q, _, hq⟩ := exists_mem_overlap_openUnion (hall p hp)
    exact ⟨⟨q, hq.1⟩, fun z hz ↦ hall z (overlap_subset_closedUnion r hz)⟩

/-- Above tangency the interior of the overlap is dense in the overlap. -/
theorem closure_open_overlap (hr : 1 < r) :
    closure (ball leftCenter r ∩ ball rightCenter r) = overlap r := by
  have hc : Convex ℝ (overlap r) :=
    (convex_closedBall leftCenter r).inter (convex_closedBall rightCenter r)
  have he : interior (overlap r) = ball leftCenter r ∩ ball rightCenter r := by
    rw [overlap, leftDisk, rightDisk, interior_inter, interior_closedBall', interior_closedBall']
  have hi : (interior (overlap r)).Nonempty := by
    rw [he]
    exact ⟨0, by simp [leftCenter, rightCenter, hr]⟩
  have hclosed : IsClosed (overlap r) := isClosed_closedBall.inter isClosed_closedBall
  rw [← he, hc.closure_interior_eq_closure_of_nonempty_interior hi, hclosed.closure_eq]

/-- The overlap condition is closed even at tangency. Requiring an infinite orbit
of zero excludes the empty and tangent domains from the closed-set description. -/
theorem isClosed_allInfinite_overlap (m n : ℕ) :
    IsClosed {r : ℝ | AllInfinite m n r (overlap r)} := by
  have hi (p : ℂ) : IsClosed {r : ℝ | (orbit m n r r p).Infinite} := by
    rcases infinite_orbit_radii m n p with h | ⟨s, _, h⟩
    · rw [h]; exact isClosed_empty
    · rw [h]; exact isClosed_Ici
  have he : {r : ℝ | AllInfinite m n r (overlap r)} =
      {r | (orbit m n r r 0).Infinite} ∩
        ⋂ p : ℂ, (Iic (max (dist p leftCenter) (dist p rightCenter)) ∪
          {r : ℝ | (orbit m n r r p).Infinite}) := by
    ext r
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_Iic, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hp⟩, h⟩
      have hr := one_lt_of_infinite (h p hp)
      refine ⟨h 0 (by simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, hr.le]),
        fun q ↦ or_iff_not_imp_left.mpr fun hq ↦ ?_⟩
      obtain ⟨hl, hb⟩ := max_lt_iff.mp (lt_of_not_ge hq)
      exact h q ⟨mem_closedBall.mpr hl.le, mem_closedBall.mpr hb.le⟩
    · rintro ⟨h0, h⟩
      have hr := one_lt_of_infinite h0
      refine ⟨⟨0, by simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, hr.le]⟩, ?_⟩
      rw [← closure_open_overlap hr]
      refine closure_minimal ?_ (isClosed_setOf_infinite_orbit m n r)
      exact fun q hq ↦ (h q).resolve_left
        (max_lt (mem_ball.mp hq.1) (mem_ball.mp hq.2)).not_ge
  rw [he]
  exact (hi 0).inter (isClosed_iInter fun p ↦ isClosed_Iic.union (hi p))

/-- The infimum for universal infinitude on the overlap is attained. -/
theorem allInfinite_overlap_sInf (h : Admissible m n) :
    let s := sInf (positiveRadii (AllInfinite m n) overlap)
    AllInfinite m n s (overlap s) := by
  have hne : (positiveRadii (AllInfinite m n) overlap).Nonempty :=
    ⟨_, by linarith [two_le_superRadius h], (allInfinite_overlap_iff_closedUnion h
      (two_le_superRadius h)).mpr (allInfinite_superRadius h)⟩
  have hcl := closure_mono (show positiveRadii (AllInfinite m n) overlap ⊆
    {s | AllInfinite m n s (overlap s)} from fun _ hs ↦ hs.2)
    (csInf_mem_closure hne bddBelow_positiveRadii)
  rwa [(isClosed_allInfinite_overlap m n).closure_eq] at hcl

end TDCSG.Supercritical

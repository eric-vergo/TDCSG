/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SegmentCoverPlane
public import TDCSG.Family.SegmentLine
public import TDCSG.Family.SegmentLineChord
public import TDCSG.Family.SegmentMesh
public import TDCSG.Family.SegmentTube
public import TDCSG.Family.SplitCubeSegment
public import TDCSG.Family.SplitCubeThreshold
import TDCSG.CriticalRadius.SegmentAttainment

/-!
# Segments of infinite orbits and uniformly wide split cubes

At any radius, a nondegenerate segment of infinite orbits is equivalent to a positive
uniform width for split cubes at all larger radii. The cubes can be chosen arbitrarily
thin with word counts bounded linearly in the reciprocal of the radius gap.

If no such segment exists, every infinite seed admits arbitrarily small independent
frame shifts and the widths shrink uniformly over all finite word counts.
-/

public section

open Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R S L : ℝ} {p q x : ℂ}

/-- A segment of infinite orbits gives arbitrarily thin split cubes with a common
positive lower bound on the long edge at every larger radius. -/
theorem exists_thin_splitCube_of_infinite_orbit_segment (hpq : p ≠ q)
    (h : ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite) :
    ∃ L > 0, ∀ r > R, ∀ η > 0, ∃ (M : ℕ) (a v w d : ℂ),
      L ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < η ∧ SplitCube n r M a v w d := by
  have hn := order_ne_zero_of_nonempty
    ⟨R, infinite_GG_of_infinite_orbit (h p (left_mem_segment ℝ p q))⟩
  by_cases hb : ∀ z ∈ segment ℝ p q, HasSmallFrameBasis n R z
  · refine ⟨dist p q / 4, div_pos (dist_pos.2 hpq) (by norm_num), fun r hr η hη ↦ ?_⟩
    obtain ⟨s, hRs, hsr⟩ := exists_between hr
    exact exists_thin_splitCube_of_segment_subset_interior_frameEndpoints hn hsr hpq
      (segment_subset_interior_closure_frameEndpoints hRs hb) hη
  · push Not at hb
    obtain ⟨z, hz, hbad⟩ := hb
    obtain ⟨a, b, α, hab, hα, hd⟩ :=
      exists_segment_frameEndpoints_of_not_hasSmallFrameBasis hn (h z hz) hbad
    exact ⟨dist a b / 4, div_pos (dist_pos.2 hab) (by norm_num), fun _ hr _ hη ↦
      exists_thin_splitCube_of_dense_segment hn hr hab hα hd hη⟩

/-- A segment gives arbitrarily thin cubes with a common positive length and an
explicit bound on the number of words per face. -/
theorem hasThinSplitCubes_mesh_of_infinite_orbit_segment (hpq : p ≠ q)
    (h : ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite) :
    ∃ L > 0, ∀ r > R, HasThinSplitCubes n r (⌊(R + 1) / (r - R)⌋₊ + 1) L := by
  obtain ⟨L, hL, hc⟩ := exists_thin_splitCube_of_infinite_orbit_segment hpq h
  exact ⟨L, hL, fun _ hr ↦ hasThinSplitCubes_mesh_of_forall_gt hc hr⟩

/-- Uniformly positive width with unrestricted finite word counts above a radius is
equivalent to a nondegenerate segment of infinite orbits at that radius. -/
theorem hasSplitCube_forall_gt_iff_exists_infinite_orbit_segment :
    (∃ L > 0, ∀ r > R, ∃ M, HasSplitCube n r M L) ↔
    ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite := by
  constructor
  · rintro ⟨L, hL, hc⟩
    obtain ⟨p, q, hpq, h⟩ := exists_infinite_orbit_segment_of_forall_gt
      (n := n) (R := R) (ε := L / 2) fun r hr ↦ by
        obtain ⟨M, hM⟩ := hc r hr
        exact hM.exists_infinite_orbit_segment
    exact ⟨p, q, dist_pos.1 ((half_pos hL).trans_le hpq), h⟩
  · rintro ⟨p, q, hpq, h⟩
    obtain ⟨L, hL, hc⟩ := hasThinSplitCubes_mesh_of_infinite_orbit_segment hpq h
    exact ⟨L, hL, fun r hr ↦ ⟨_, (hc r hr).hasSplitCube⟩⟩

/-- The same segment criterion holds with arbitrarily thin cubes and an explicit
linear bound on word count. -/
theorem hasThinSplitCubes_mesh_iff_exists_infinite_orbit_segment :
    (∃ L > 0, ∀ r > R, HasThinSplitCubes n r (⌊(R + 1) / (r - R)⌋₊ + 1) L) ↔
    ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite := by
  constructor
  · rintro ⟨L, hL, hc⟩
    exact hasSplitCube_forall_gt_iff_exists_infinite_orbit_segment.1
      ⟨L, hL, fun r hr ↦ ⟨_, (hc r hr).hasSplitCube⟩⟩
  · rintro ⟨p, q, hpq, h⟩
    exact hasThinSplitCubes_mesh_of_infinite_orbit_segment hpq h

/-- Unrestricted word counts giving a common positive width can be replaced by a
linear bound, possibly with a smaller common width. -/
theorem hasSplitCube_linear_mesh_of_forall_gt
    (h : ∃ L > 0, ∀ r > R, ∃ M, HasSplitCube n r M L) :
    ∃ L > 0, ∀ r > R, HasSplitCube n r (⌊(R + 1) / (r - R)⌋₊ + 1) L := by
  obtain ⟨L, hL, hc⟩ := hasThinSplitCubes_mesh_iff_exists_infinite_orbit_segment.2
    (hasSplitCube_forall_gt_iff_exists_infinite_orbit_segment.1 h)
  exact ⟨L, hL, fun r hr ↦ (hc r hr).hasSplitCube⟩

/-- Without a segment the widths shrink uniformly over every finite word count. -/
theorem exists_not_hasSplitCube_of_no_infinite_orbit_segment
    (h : ¬ ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite)
    (hL : 0 < L) : ∃ s > R, ∀ r ≤ s, ∀ M : ℕ, ¬ HasSplitCube n r M L := by
  have hfail : ¬ ∀ s > R, ∃ M, HasSplitCube n s M L :=
    fun hc ↦ h (hasSplitCube_forall_gt_iff_exists_infinite_orbit_segment.1 ⟨L, hL, hc⟩)
  push Not at hfail
  obtain ⟨s, hs, hnot⟩ := hfail
  exact ⟨s, hs, fun r hrs M hc ↦ hnot M (hc.mono hrs)⟩

/-- If there is no segment, every infinite seed has arbitrarily small independent
shifts. A failure would supply a dense segment of endpoints and hence wide cubes. -/
theorem hasSmallFrameBasis_of_no_infinite_orbit_segment
    (h : ¬ ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite)
    (hx : (orbit n n R R x).Infinite) : HasSmallFrameBasis n R x := by
  by_contra hb
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨p, q, α, hpq, hα, hd⟩ :=
    exists_segment_frameEndpoints_of_not_hasSmallFrameBasis hn hx hb
  obtain ⟨s, hs, hnot⟩ := exists_not_hasSplitCube_of_no_infinite_orbit_segment h
    (div_pos (dist_pos.2 hpq) (show (0 : ℝ) < 4 by norm_num))
  obtain ⟨M, a, v, w, d, hv, -, hc⟩ :=
    exists_thin_splitCube_of_dense_segment hn hs hpq hα hd one_pos
  exact hnot s le_rfl M ⟨a, v, w, d, hv.trans (le_add_of_nonneg_right (norm_nonneg _)), hc⟩

/-- Without a segment, translation endpoints from any seed of a preconnected subset
of the infinite-orbit locus are dense throughout its open tube. -/
theorem ball_subset_closure_frameEndpoints_of_no_infinite_orbit_segment
    (h : ¬ ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite)
    (hRS : R < S) {I : Set ℂ} (hI : IsPreconnected I) (hp : p ∈ I)
    (hinf : ∀ z ∈ I, (orbit n n R R z).Infinite) :
    ∀ x ∈ I, ball x (S - R) ⊆ closure (frameEndpoints n S p 1) :=
  ball_subset_closure_frameEndpoints_of_isPreconnected hRS hI hp fun z hz ↦
    hasSmallFrameBasis_of_no_infinite_orbit_segment h (hinf z hz)

/-- The segment criterion at the critical radius allows the word count to depend
on the supercritical radius. -/
theorem hasSplitCube_forall_gt_criticalRadius_iff_exists_infinite_orbit_segment :
    (∃ L > 0, ∀ r > criticalRadius n, ∃ M, HasSplitCube n r M L) ↔
    ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q,
      (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite :=
  hasSplitCube_forall_gt_iff_exists_infinite_orbit_segment

/-- A critical segment gives a common positive length with linearly bounded word
counts. Unless the radius is algebraic, every fixed word bound eventually fails
even for ordinary split cubes of this width. -/
theorem hasThinSplitCubes_of_infinite_orbit_segment_criticalRadius (hpq : p ≠ q)
    (h : ∀ z ∈ segment ℝ p q, (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite) :
    ∃ L > 0, (∀ r > criticalRadius n, HasThinSplitCubes n r
      (⌊(criticalRadius n + 1) / (r - criticalRadius n)⌋₊ + 1) L) ∧
      (IsAlgebraic ℚ (criticalRadius n) ∨
        ∀ M : ℕ, ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasSplitCube n r M L) := by
  obtain ⟨L, hL, hc⟩ := hasThinSplitCubes_mesh_of_infinite_orbit_segment hpq h
  exact ⟨L, hL, hc, or_iff_not_imp_left.2 fun hR M ↦
    exists_not_hasSplitCube_of_not_isAlgebraic_criticalRadius hR M hL⟩

end TDCSG.Family

end

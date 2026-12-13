/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCubeOrbit
import TDCSG.CriticalRadius.SegmentAttainment

/-!
# Segments of infinite orbits from split cubes

The longer base edge of a split cube has infinite orbits throughout. Uniformly wide split
cubes above the critical radius yield a segment of infinite orbits at that radius.
-/

@[expose] public section

open Set

namespace TDCSG.Family

/-- A split cube has a base edge at least half its total width whose points all have
infinite orbits. -/
theorem HasSplitCube.exists_infinite_orbit_segment {n M : ℕ} {r ε : ℝ}
    (h : HasSplitCube n r M ε) :
    ∃ p q : ℂ, ε / 2 ≤ dist p q ∧ ∀ z ∈ segment ℝ p q, (orbit n n r r z).Infinite := by
  obtain ⟨p, v, w, d, hwidth, hc⟩ := h
  have hedge {u : ℂ} (hu : ε / 2 ≤ ‖u‖)
      (hsub : segment ℝ p (p + u) ⊆ cubeFace p v w) :
      ∃ p q : ℂ, ε / 2 ≤ dist p q ∧ ∀ z ∈ segment ℝ p q, (orbit n n r r z).Infinite := by
    refine ⟨p, p + u, ?_, fun z hz ↦ hc.infinite_orbit_of_mem_cubeFace (hsub hz)⟩
    rwa [dist_comm, dist_eq_norm, add_sub_cancel_left]
  by_cases hv : ε / 2 ≤ ‖v‖
  · exact hedge hv (segment_subset_cubeFace p v w)
  · exact hedge (u := w) (by linarith) (cubeFace_comm p w v ▸ segment_subset_cubeFace p w v)

/-- Uniformly wide split cubes above the critical radius give a segment of infinite orbits
of at least half their width at the critical radius. -/
theorem exists_infinite_orbit_segment_criticalRadius_of_forall_gt_splitCube {n : ℕ} {ε : ℝ}
    (h : ∀ r > criticalRadius n, ∃ M, HasSplitCube n r M ε) :
    ∃ p q : ℂ, ε / 2 ≤ dist p q ∧ ∀ z ∈ segment ℝ p q,
      (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite :=
  exists_infinite_orbit_segment_of_forall_gt fun r hr ↦ by
    obtain ⟨M, hc⟩ := h r hr
    exact hc.exists_infinite_orbit_segment

/-- A common positive width of split cubes above the critical radius gives a nondegenerate
segment of infinite orbits at the critical radius. -/
theorem exists_nontrivial_infinite_orbit_segment_criticalRadius_of_splitCube {n : ℕ}
    (h : ∃ ε > 0, ∀ r > criticalRadius n, ∃ M, HasSplitCube n r M ε) :
    ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q,
      (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨p, q, hpq, hsegment⟩ :=
    exists_infinite_orbit_segment_criticalRadius_of_forall_gt_splitCube h
  exact ⟨p, q, dist_pos.1 ((half_pos hε).trans_le hpq), hsegment⟩

end TDCSG.Family

end

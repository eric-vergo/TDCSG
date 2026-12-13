/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FrontierChords
import TDCSG.Supercritical.ChordGeometry
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology

/-!
# Density above universal infinitude

The frontier of each orbit closure is preserved by turns in the open disks. Local
parallelism and the chord geometry therefore exclude the frontier from the connected
open core. Each orbit from the union meets the core, so its closure contains the core.
-/

public section

open Metric Set

namespace TDCSG.Supercritical

variable {m n : ℕ} {r s : ℝ} {p : ℂ}

/-- At an interior point, membership in the orbit closure is unchanged by a turn.
An interior point of the closure thus cannot be the image of a frontier point. -/
private theorem rotation_frontier (h : Admissible m n) {k : ℕ} {c : ℂ}
    (hg : ∀ t, diskPerm k c t ∈ GG m n t t) :
    MapsTo (rotation k c) (frontier (closure (orbit m n s s p)) ∩ ball c s)
      (frontier (closure (orbit m n s s p))) := by
  let C := closure (orbit m n s s p)
  have he (z : ℂ) (hz : z ∈ ball c s) : z ∈ C ↔ rotation k c z ∈ C := by
    have hsub {q : ℂ} (hq : q ∈ C) := orbit_subset_closure_of_lt (m := m) (n := n)
      (by linarith [h.left_le]) (by linarith [h.right_le]) (mem_ball.mp hz) hq
    have hmem : rotation k c z ∈ orbit m n (dist z c) (dist z c) z := by
      refine ⟨_, hg _, ?_⟩
      rw [diskPerm_apply, diskRotation_of_mem (mem_closedBall.mpr le_rfl)]
    refine ⟨fun h₀ ↦ hsub h₀ hmem, fun h₁ ↦ hsub h₁ ?_⟩
    rw [CriticalRadius.orbit_eq_of_mem hmem]
    exact mem_orbit_self _ _ _ _ _
  rw [isClosed_closure.frontier_eq]
  rintro z ⟨⟨hz, hz'⟩, hzc⟩
  refine ⟨(he z hzc).mp hz, fun hi ↦ hz' ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hc : Continuous (rotation k c) := (rotationIsometry k c).continuous
  filter_upwards [isOpen_ball.mem_nhds hzc, hc.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hi)] with y hy hy'
  exact (he y hy).mpr hy'

private theorem core_connected : IsPreconnected (openUnion 2) := by
  exact IsPreconnected.union 0 (by norm_num [mem_ball, leftCenter])
    (by norm_num [mem_ball, rightCenter]) (convex_ball _ _).isPreconnected
    (convex_ball _ _).isPreconnected

/-- Once every seed has infinite orbit at a radius at least two, every seed in the
closed union at each strictly larger radius has dense orbit there. -/
theorem allDense_of_allInfinite_of_lt (h : Admissible m n) (hr : 2 ≤ r) (hrs : r < s)
    (hall : AllInfinite m n r (closedUnion r)) : AllDense m n s (closedUnion s) := by
  have hs := hr.trans_lt hrs
  refine ⟨(openUnion_nonempty (show 0 < s by linarith)).mono (openUnion_subset_closedUnion s),
    fun p hp ↦ ?_⟩
  let C := closure (orbit m n s s p)
  have havoid (z : ℂ) (hz : z ∈ openUnion 2) (hc : z ∈ C) : z ∈ interior C := by
    by_contra hnot
    have hf : z ∈ frontier C := ⟨subset_closure hc, hnot⟩
    exact chordGeometry_false h.left_le h.right_le hs ⟨z, hf, hz⟩
      (rotation_frontier h (fun t ↦ permA_mem_GG m n t t))
      (rotation_frontier h (fun t ↦ permB_mem_GG m n t t))
      (frontier_chord h hr hrs hall p) (frontier_parallel h hr hrs hall p)
  obtain ⟨z, hz, hz'⟩ := orbit_meets_core h.left_le h.right_le h.orders hp
  apply denseOrbit_of_core h.left_le h.right_le h.orders (by linarith)
  refine Subset.trans (core_connected.subset_of_closure_inter_subset isOpen_interior
    ⟨z, hz', havoid z hz' (subset_closure hz)⟩ ?_) interior_subset
  rintro y ⟨hy, hy'⟩
  exact havoid y hy' (closure_minimal interior_subset isClosed_closure hy)

end TDCSG.Supercritical

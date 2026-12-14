/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FrontierChords
public import TDCSG.Supercritical.OverlapMono
import all TDCSG.Supercritical.Descent
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Frontier patches from infinitude at smaller radii

The closed sets used here contain the smaller-radius orbits of their points.
This includes closures of closed orbits and closures of strict orbits.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Supercritical.Annulus

variable {m n k : ℕ} {s r : ℝ} {x c p : ℂ} {C : Set ℂ}

/-- A closed set preserved by the action at every smaller radius. -/
structure Stable (m n : ℕ) (s : ℝ) (C : Set ℂ) : Prop where
  closed : IsClosed C
  sub : ∀ {r : ℝ}, r < s → ∀ {x : ℂ}, x ∈ C → orbit m n r r x ⊆ C

theorem closed_orbit (hm : m ≠ 0) (hn : n ≠ 0) (p : ℂ) :
    Stable m n s (closure (orbit m n s s p)) :=
  ⟨isClosed_closure, fun h _ hx ↦ orbit_subset_closure_of_lt hm hn h hx⟩

/-- At mixed orders the strict action uses the union of all smaller orbits. -/
def smaller (m n : ℕ) (s : ℝ) (p : ℂ) : Set ℂ :=
  {x | ∃ t < s, x ∈ orbit m n t t p}

theorem strict_orbit (hm : m ≠ 0) (hn : n ≠ 0) (p : ℂ) :
    Stable m n s (closure (smaller m n s p)) := by
  refine ⟨isClosed_closure, ?_⟩
  intro r hr x hx
  obtain ⟨t, ht, hts⟩ := exists_between hr
  have hmap {k : ℕ} {c : ℂ} (hg : ∀ d, diskPerm k c d ∈ GG m n d d) :
      MapsTo (diskRotation k c t) (smaller m n s p) (smaller m n s p) := by
    rintro y ⟨d, hd, hy⟩
    let l := max t d
    have hyl : y ∈ orbit m n l l p := orbit_mono _ _ (le_max_right ..) (le_max_right ..) p hy
    refine ⟨l, max_lt hts hd, ?_⟩
    by_cases hc : y ∈ closedBall c t
    · rw [diskRotation_of_mem hc, ← diskRotation_of_mem (closedBall_subset_closedBall
        (show t ≤ l from le_max_left ..) hc)]
      exact apply_mem_orbit (hg l) hyl
    · rwa [diskRotation_of_notMem hc]
  apply orbit_subset hx
  · apply mem_preserving_of_mapsTo hm (iterate_genA_self hm r)
    exact mapsTo_closure_of_lt ht (hmap (fun d ↦ permA_mem_GG m n d d))
  · apply mem_preserving_of_mapsTo hn (iterate_genB_self hn r)
    exact mapsTo_closure_of_lt ht (hmap (fun d ↦ permB_mem_GG m n d d))

theorem Stable.iff_orbit (h : Stable m n s C) (hr : r < s)
    {y : ℂ} (hy : y ∈ orbit m n r r x) : x ∈ C ↔ y ∈ C :=
  ⟨fun hx ↦ h.sub hr hx hy, fun hy' ↦ h.sub hr hy' (by
    rw [orbit_eq_of_mem hy]
    exact mem_orbit_self ..)⟩

theorem turn_mem (hg : ∀ t, diskPerm k c t ∈ GG m n t t)
    (hx : x ∈ closedBall c r) (j : ℕ) :
    c + Letter.factor k .a ^ j * (x - c) ∈ orbit m n r r x := by
  have hmap : MapsTo (diskRotation k c r) (orbit m n r r x) (orbit m n r r x) :=
    fun _ hy ↦ apply_mem_orbit (hg r) hy
  have he := hmap.iterate j (mem_orbit_self _ _ _ _ _)
  rwa [iterate_diskRotation_of_mem hx, iterate_rotation] at he

theorem Stable.rotate (h : Stable m n s C) (hg : ∀ t, diskPerm k c t ∈ GG m n t t) :
    MapsTo (rotation k c) (frontier C ∩ ball c s) (frontier C) := by
  have he (z : ℂ) (hz : z ∈ ball c s) : z ∈ C ↔ rotation k c z ∈ C := by
    apply h.iff_orbit (mem_ball.mp hz)
    refine ⟨_, hg _, ?_⟩
    rw [diskPerm_apply, diskRotation_of_mem (mem_closedBall.mpr le_rfl)]
  rw [h.closed.frontier_eq]
  rintro z ⟨⟨hz, hz'⟩, hzc⟩
  refine ⟨(he z hzc).mp hz, fun hi ↦ hz' ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hc : Continuous (rotation k c) := (rotationIsometry k c).continuous
  filter_upwards [isOpen_ball.mem_nhds hzc, hc.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hi)] with y hy hy'
  exact (he y hy).mpr hy'

/-- It suffices to have infinitude at some strictly smaller radius depending
on the point. The shifts are obtained at an intermediate radius. -/
theorem Stable.patch (h : Stable m n s C) (hm : 0 < m) (hn : 0 < n)
    (hrs : r < s) (hx : x ∈ closedUnion r) (hi : (orbit m n r r x).Infinite) :
    HasLinePatch (frontier C) x := by
  obtain ⟨t, ht, hts⟩ := exists_between hrs
  obtain ⟨d, hd, hsmall⟩ := localShifts_of_infinite hm hn ht hx hi
  rw [← h.closed.closure_eq]
  refine frontier_direction_of_shifts ?_ hd
  intro ε hε
  obtain ⟨w, hw, he, hmove⟩ := hsmall ε hε
  exact ⟨w, hw, he, fun z hz ↦ h.iff_orbit hts (hmove z hz)⟩

end TDCSG.Supercritical.Annulus

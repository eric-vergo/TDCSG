/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalInterior

/-!
# Full orbits around a minimal strict set

The intersection of each full orbit with its minimal strict set is dense in that set. At a
transcendental radius, a minimal strict set with nonempty interior has a neighborhood in which
all exterior points have uniformly bounded full orbit sizes.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K L : Set ℂ} {p : ℂ}

/-- A compact family of finite restricted orbits in a fixed closed set has a common upper bound
on a neighborhood. -/
theorem exists_open_encard_restrictedOrbit_le
    (hn : n ≠ 0) (hK : IsCompact K) (hL : IsClosed L)
    (hfin : ∀ p ∈ K, (restrictedOrbit n r L p).Finite) :
    ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧
      ∃ M : ℕ, ∀ p ∈ W, (restrictedOrbit n r L p).encard ≤ M := by
  let U (M : ℕ) := interior {q : ℂ | (restrictedOrbit n r L q).encard ≤ M}
  have hu : Monotone U := by
    intro a b hab
    apply interior_mono
    intro q hq
    change (restrictedOrbit n r L q).encard ≤ (a : ℕ∞) at hq
    exact hq.trans (by exact_mod_cast hab)
  have hcover : K ⊆ ⋃ M, U M := by
    intro p hp
    obtain ⟨M, hM⟩ := exists_eventually_encard_restrictedOrbit_le_of_finite hn hL (hfin p hp)
    exact mem_iUnion.2 ⟨M, mem_interior_iff_mem_nhds.2 hM⟩
  obtain ⟨M, hM⟩ := hK.elim_directed_cover U (fun _ ↦ isOpen_interior) hcover
    (fun a b ↦ ⟨max a b, hu (le_max_left _ _), hu (le_max_right _ _)⟩)
  exact ⟨U M, isOpen_interior, hM, M, fun _ hp ↦ interior_subset hp⟩

/-- Restricting an orbit to a set that already contains it preserves the orbit. -/
theorem restrictedOrbit_eq_orbit_of_subset
    (hn : n ≠ 0) (h : orbit n n r r p ⊆ L) :
    restrictedOrbit n r L p = orbit n n r r p := by
  refine (restrictedOrbit_subset_orbit n r L p).antisymm ?_
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (diskPerm n c r) (restrictedOrbit n r L p) (restrictedOrbit n r L p) := by
    intro x hx
    rw [diskPerm_apply]
    by_cases hxc : x ∈ closedBall c r
    · rw [diskRotation_of_mem hxc]
      have hrot := h (apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc)
        (restrictedOrbit_subset_orbit n r L p hx))
      exact RestrictedReach.step hx hc hxc (by
        simpa only [diskPerm_apply, diskRotation_of_mem hxc] using hrot)
    · rwa [diskRotation_of_notMem hxc]
  exact orbit_subset (RestrictedReach.self (h (mem_orbit_self n n r r p)))
    (mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (hmaps (by simp)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hmaps (by simp)))

/-- The part of each full orbit inside a minimal strict set is dense in the set. -/
theorem IsMinimalStrictSet.closure_orbit_inter_eq
    (hK : IsMinimalStrictSet n r K) (hp : p ∈ K) :
    closure (orbit n n r r p ∩ K) = K := by
  obtain ⟨x, hx, hinf⟩ := hK.exists_infinite_strictOrbit_mem_restrictedOrbit hp
  have hxK := RestrictedReach.mem hx
  have hxO := restrictedOrbit_subset_orbit n r K p hx
  refine (closure_minimal inter_subset_right hK.compact.isClosed).antisymm ?_
  refine (hK.dense x hxK hinf).symm.subset.trans (closure_mono ?_)
  intro y hy
  exact ⟨(orbit_eq_of_mem hxO).subset (strictOrbit_subset_orbit n r x hy),
    hK.invariant x hxK hy⟩

/-- At a transcendental radius, every full orbit of a minimal strict set with nonempty interior
has closure equal to the set. -/
theorem IsMinimalStrictSet.closure_orbit_eq
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty)
    (hr : ¬ IsAlgebraic ℚ r) (hp : p ∈ K) : closure (orbit n n r r p) = K := by
  simpa only [inter_eq_left.2 (hK.orbit_subset hInt hr hp)] using hK.closure_orbit_inter_eq hp

/-- A minimal strict set with nonempty interior at a transcendental radius has an open
neighborhood whose exterior points have uniformly bounded full orbit sizes. -/
theorem IsMinimalStrictSet.exists_open_encard_orbit_le
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty) (hr : ¬ IsAlgebraic ℚ r) :
    ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ ∃ M : ℕ, ∀ p ∈ W \ K, (orbit n n r r p).encard ≤ M := by
  let L := (interior K)ᶜ
  have hfin (p : ℂ) (hp : p ∈ K) : (restrictedOrbit n r L p).Finite := by
    refine (finite_orbit_inter_finite_strictOrbit hK.order_ne_zero (hK.infinite p hp)).subset ?_
    intro x hx
    have hxO := restrictedOrbit_subset_orbit n r L p hx
    refine ⟨hxO, hK.finite_strictOrbit_of_mem_frontier hInt ?_⟩
    rw [hK.compact.isClosed.frontier_eq]
    exact ⟨hK.orbit_subset hInt hr hp hxO, RestrictedReach.mem hx⟩
  obtain ⟨W, hW, hKW, M, hM⟩ := exists_open_encard_restrictedOrbit_le
    hK.order_ne_zero hK.compact isOpen_interior.isClosed_compl hfin
  refine ⟨W, hW, hKW, M, fun p hp ↦ ?_⟩
  have hsub : orbit n n r r p ⊆ L := by
    intro x hx hxI
    have hpO : p ∈ orbit n n r r x := (orbit_eq_of_mem hx).symm ▸ mem_orbit_self n n r r p
    exact hp.2 (hK.orbit_subset hInt hr (interior_subset hxI) hpO)
  rw [← restrictedOrbit_eq_orbit_of_subset hK.order_ne_zero hsub]
  exact hM p hp.1

end TDCSG.CriticalRadius

end

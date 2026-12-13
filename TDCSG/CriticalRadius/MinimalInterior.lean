/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
import TDCSG.Family.StrictInterior

/-!
# Minimal strict sets with nonempty interior

Strict invariance passes to the interior. A minimal strict set with nonempty interior is the
closure of that interior, and all its frontier points have finite strict orbits. At a
transcendental radius, the interior points have infinite strict orbits.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ}

/-- Every strict orbit from an interior point of a strict-invariant set stays in the interior. -/
theorem strictOrbit_subset_interior (hn : n ≠ 0)
    (hK : ∀ x ∈ K, strictOrbit n r x ⊆ K) (hp : p ∈ interior K) :
    strictOrbit n r p ⊆ interior K := by
  apply strictOrbit_subset_of_rotation hn _ hp
  intro x hx c hc hxc
  let e := rotationIsometry n c
  have hopen : IsOpen (e '' (interior K ∩ ball c r)) :=
    e.toHomeomorph.isOpenMap _ (isOpen_interior.inter isOpen_ball)
  refine mem_interior_iff_mem_nhds.2 <| mem_of_superset
    (hopen.mem_nhds (mem_image_of_mem e ⟨hx, hxc⟩)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hK y (interior_subset hy.1) (rotation_mem_strictOrbit_of_mem_ball hc hy.2)

/-- An infinite strict orbit in a minimal strict set with nonempty interior starts in the
interior. -/
theorem IsMinimalStrictSet.mem_interior_of_infinite_strictOrbit
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty)
    (hp : p ∈ K) (hinf : (strictOrbit n r p).Infinite) : p ∈ interior K := by
  obtain ⟨x, hx⟩ := hInt
  have hxc : x ∈ closure (strictOrbit n r p) := hK.dense p hp hinf ▸ interior_subset hx
  obtain ⟨q, hq, hqp⟩ := _root_.mem_closure_iff.1 hxc _ isOpen_interior hx
  exact strictOrbit_subset_interior hK.order_ne_zero hK.invariant hq
    (mem_strictOrbit_comm.1 hqp)

/-- A minimal strict set with nonempty interior is the closure of its interior. -/
theorem IsMinimalStrictSet.closure_interior_eq
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty) : closure (interior K) = K := by
  obtain ⟨p, hp, hinf⟩ := hK.exists_infinite
  refine (closure_minimal interior_subset hK.compact.isClosed).antisymm ?_
  refine (hK.dense p hp hinf).symm.subset.trans (closure_mono ?_)
  exact (strictOrbit_subset_interior hK.order_ne_zero hK.invariant
    (hK.mem_interior_of_infinite_strictOrbit hInt hp hinf))

/-- Every frontier point of a minimal strict set with nonempty interior has finite strict
orbit. -/
theorem IsMinimalStrictSet.finite_strictOrbit_of_mem_frontier
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty)
    (hp : p ∈ frontier K) : (strictOrbit n r p).Finite := by
  rw [hK.compact.isClosed.frontier_eq] at hp
  exact not_infinite.1 fun hinf ↦ hp.2 (hK.mem_interior_of_infinite_strictOrbit hInt hp.1 hinf)

/-- At a transcendental radius, every interior point of a minimal strict set has infinite
strict orbit. -/
theorem IsMinimalStrictSet.infinite_strictOrbit_of_mem_interior
    (hK : IsMinimalStrictSet n r K) (hr : ¬ IsAlgebraic ℚ r) (hp : p ∈ interior K) :
    (strictOrbit n r p).Infinite := by
  intro hfin
  have hsub : K ⊆ {x : ℂ | (orbit n n r r x).Infinite} := fun x hx ↦ hK.infinite x hx
  have hi := interior_mono hsub hp
  have hiso := Family.finitelyIsolated_of_mem_interior_infinite_orbit hK.order_ne_zero hfin hi
  exact hr (Family.isAlgebraic_of_mem_infiniteIsolationRadii ⟨p, hiso, interior_subset hi⟩)

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
import Mathlib.Analysis.Convex.Topology
import TDCSG.Family.StrictInterior

/-!
# Minimal strict sets with nonempty interior

Strict invariance passes to the interior. A minimal strict set with nonempty interior is the
closure of that interior, and all its frontier points have finite strict orbits. At a
transcendental radius, the interior points have infinite strict orbits and every full orbit
from the set stays in the set.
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

/-- At a transcendental radius, a finite path can be made strict by perturbing its seed. -/
theorem ReachableFrame.mem_closure_exists_lt {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hn : n ≠ 0) (hr : ¬ IsAlgebraic ℚ r) :
    p ∈ closure {q : ℂ | ∃ s < r, ReachableFrame n s q f} := by
  classical
  obtain ⟨A, halg, hA, hreach⟩ := hf.exists_finite_support hn
  rcases A.eq_empty_or_nonempty with hA₀ | hAne
  · exact subset_closure ⟨r - 1, sub_lt_self _ zero_lt_one, hreach p _ (by simp [hA₀])⟩
  have hsmaller : ∃ s < r, ∃ q : ℂ, (A : Set ℂ) ⊆ closedBall q s := by
    by_contra! h
    exact hr (isAlgebraic_of_isLeast_enclosing_radius A.finite_toSet.isCompact hA
      ⟨⟨p, hA⟩, fun s ⟨q, hq⟩ ↦ not_lt.1 fun hs ↦ h s hs q hq⟩ fun a ha ↦ halg a ha.1)
  obtain ⟨s, hs, q, hq⟩ := hsmaller
  let D : Set ℂ := ⋂ a ∈ A, closedBall a r
  have hD : Convex ℝ D := convex_iInter₂ fun a _ ↦ convex_closedBall a r
  have hpD : p ∈ D := mem_iInter₂.2 fun a ha ↦
    mem_closedBall.2 (by simpa only [dist_comm] using mem_closedBall.1 (hA ha))
  have hqD : q ∈ interior D := by
    refine interior_maximal (t := ⋂ a ∈ A, ball a r) ?_
      (isOpen_biInter_finset fun _ _ ↦ isOpen_ball) ?_
    · intro z hz
      exact mem_iInter₂.2 fun a ha ↦ ball_subset_closedBall (mem_iInter₂.1 hz a ha)
    · refine mem_iInter₂.2 fun a ha ↦ mem_ball.2 ?_
      rw [dist_comm]
      exact (mem_closedBall.1 (hq ha)).trans_lt hs
  have hpC : p ∈ closure (interior D) :=
    (hD.closure_interior_eq_closure_of_nonempty_interior ⟨q, hqD⟩).symm ▸ subset_closure hpD
  refine closure_mono ?_ hpC
  intro x hx
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image (fun b ↦ dist b x) hAne
  have hxBall : x ∈ ball a r := by
    rw [← interior_closedBall' a r]
    have hsub : D ⊆ closedBall a r := fun _ hz ↦ mem_iInter₂.1 hz a ha
    exact interior_mono hsub hx
  exact ⟨dist a x, by simpa only [dist_comm] using mem_ball.1 hxBall,
    hreach x _ fun b hb ↦ mem_closedBall.2 (hmax b hb)⟩

/-- In any infinite full orbit, only finitely many points have finite strict orbits. -/
theorem finite_orbit_inter_finite_strictOrbit (hn : n ≠ 0) (hp : (orbit n n r r p).Infinite) :
    (orbit n n r r p ∩ {x : ℂ | (strictOrbit n r x).Finite}).Finite := by
  classical
  let O := orbit n n r r p
  by_cases hdis : Disjoint O (diskBoundary r)
  · refine finite_empty.subset ?_
    rintro x ⟨hx, hxfin⟩
    have heq := strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hdis
    have hxs : x ∈ strictOrbit n r p := heq.symm ▸ hx
    have hxo := (strictOrbit_eq_of_mem hxs).trans heq
    exact (hp (hxo ▸ hxfin)).elim
  · obtain ⟨b, hb, hbB⟩ := not_disjoint_iff.1 hdis
    have hcover : O = ⋃ y ∈ O ∩ diskBoundary r, strictOrbit n r y := by
      rw [show O = orbit n n r r b from (orbit_eq_of_mem hb).symm]
      exact orbit_eq_iUnion_strictOrbit hn hbB
    let B := (O ∩ diskBoundary r) ∩ {x : ℂ | (strictOrbit n r x).Finite}
    have hB : B.Finite := (finite_orbit_inter_diskBoundary_unconditional n r p).subset
      inter_subset_left
    refine (hB.biUnion fun _ h ↦ h.2).subset ?_
    rintro x ⟨hx, hxfin⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover.subset hx)
    have hyfin : (strictOrbit n r y).Finite := (strictOrbit_eq_of_mem hxy) ▸ hxfin
    exact mem_iUnion₂.2 ⟨y, ⟨hy, hyfin⟩, hxy⟩

/-- From each of its points, a minimal strict set permits a path to an infinite strict orbit. -/
theorem IsMinimalStrictSet.exists_infinite_strictOrbit_mem_restrictedOrbit
    (hK : IsMinimalStrictSet n r K) (hp : p ∈ K) :
    ∃ x ∈ restrictedOrbit n r K p, (strictOrbit n r x).Infinite := by
  by_contra! hfinite
  apply hK.infinite_restrictedOrbit hp
  exact (finite_orbit_inter_finite_strictOrbit hK.order_ne_zero (hK.infinite p hp)).subset
    fun x hx ↦ ⟨restrictedOrbit_subset_orbit n r K p hx, hfinite x hx⟩

/-- Every point of a minimal strict set with nonempty interior can reach the interior by full
moves. -/
theorem IsMinimalStrictSet.exists_mem_interior_of_mem
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty) (hp : p ∈ K) :
    (orbit n n r r p ∩ interior K).Nonempty := by
  obtain ⟨x, hx, hinf⟩ := hK.exists_infinite_strictOrbit_mem_restrictedOrbit hp
  exact ⟨x, restrictedOrbit_subset_orbit n r K p hx,
    hK.mem_interior_of_infinite_strictOrbit hInt (RestrictedReach.mem hx) hinf⟩

/-- At a transcendental radius, a minimal strict set with nonempty interior is invariant under
full moves. -/
theorem IsMinimalStrictSet.orbit_subset
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty)
    (hr : ¬ IsAlgebraic ℚ r) (hp : p ∈ K) :
    orbit n n r r p ⊆ K := by
  intro x hx
  obtain ⟨y, hyp, hy⟩ := hK.exists_mem_interior_of_mem hInt hp
  have hyx : y ∈ orbit n n r r x := (orbit_eq_of_mem hx).symm ▸ hyp
  rw [← image_reachableFrames_eq_orbit hK.order_ne_zero] at hyx
  obtain ⟨f, hf, rfl⟩ := hyx
  let U : Set ℂ := (fun z : ℂ ↦ f.1 * z + f.2) ⁻¹' interior K
  have hcont : Continuous (fun z : ℂ ↦ f.1 * z + f.2) := by fun_prop
  have hopen : IsOpen U := isOpen_interior.preimage hcont
  have hnear := hopen.closure_inter ⟨ReachableFrame.mem_closure_exists_lt hf hK.order_ne_zero hr,
    hy⟩
  refine closure_minimal ?_ hK.compact.isClosed hnear
  rintro z ⟨⟨s, hs, hz⟩, hzU⟩
  exact hK.invariant _ (interior_subset hzU) (mem_strictOrbit_comm.1 ⟨s, hs, hz.eval_mem_orbit⟩)

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundaryFreeOrbit

/-!
# Minimal compact sets for strict disk moves

We minimize compact sets of points with infinite full orbit which are invariant under strict
moves and contain at least one infinite strict orbit. Minimality is equivalent to density of
every infinite strict orbit in the set.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- A compact set of points with infinite full orbit, minimal among those invariant under
strict moves and containing an infinite strict orbit. -/
structure IsMinimalStrictSet (n : ℕ) (r : ℝ) (K : Set ℂ) : Prop where
  compact : IsCompact K
  infinite : ∀ x ∈ K, (orbit n n r r x).Infinite
  invariant : ∀ x ∈ K, strictOrbit n r x ⊆ K
  exists_infinite : ∃ x ∈ K, (strictOrbit n r x).Infinite
  dense : ∀ x ∈ K, (strictOrbit n r x).Infinite → closure (strictOrbit n r x) = K

variable {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ}

/-- A minimal strict set witnesses a nonzero order. -/
theorem IsMinimalStrictSet.order_ne_zero (h : IsMinimalStrictSet n r K) : n ≠ 0 :=
  order_ne_zero_of_nonempty ⟨r, infinite_GG_iff_exists_infinite_strictOrbit.2
    ⟨_, h.exists_infinite.choose_spec.2⟩⟩

/-- Invariance under rotations of the open disks suffices to contain each strict orbit. -/
theorem strictOrbit_subset_of_rotation (hn : n ≠ 0)
    (h : ∀ x ∈ K, ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), x ∈ ball c r → rotation n c x ∈ K)
    (hp : p ∈ K) : strictOrbit n r p ⊆ K := by
  rintro y ⟨s, hs, hy⟩
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (diskPerm n c s) K K := by
    intro x hx
    rw [diskPerm_apply]
    by_cases hxc : x ∈ closedBall c s
    · rw [diskRotation_of_mem hxc]
      exact h x hx c hc (closedBall_subset_ball hs hxc)
    · rwa [diskRotation_of_notMem hxc]
  exact orbit_subset hp
    (mem_preserving_of_mapsTo hn (iterate_genA_self hn s) (hmaps (by simp)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn s) (hmaps (by simp))) hy

/-- Strict paths in an invariant set are paths for its restricted full moves. -/
theorem strictOrbit_subset_restrictedOrbit (hn : n ≠ 0)
    (hK : ∀ x ∈ K, strictOrbit n r x ⊆ K) (hp : p ∈ K) :
    strictOrbit n r p ⊆ restrictedOrbit n r K p := by
  refine strictOrbit_subset_of_rotation hn ?_ (RestrictedReach.self hp)
  intro x hx c hc hxc
  exact RestrictedReach.step hx hc (ball_subset_closedBall hxc)
    (hK x (RestrictedReach.mem hx) (rotation_mem_strictOrbit_of_mem_ball hc hxc))

/-- The closure of a set invariant under strict moves is invariant under strict moves. -/
theorem strictOrbit_subset_of_mem_closure (hn : n ≠ 0)
    (hK : ∀ x ∈ K, strictOrbit n r x ⊆ K) (hp : p ∈ closure K) :
    strictOrbit n r p ⊆ closure K := by
  refine strictOrbit_subset_of_rotation hn ?_ hp
  intro x hx c hc hxc
  have hmaps : MapsTo (rotation n c) (K ∩ ball c r) K :=
    fun y hy ↦ hK y hy.1 (rotation_mem_strictOrbit_of_mem_ball hc hy.2)
  have hcont : Continuous (rotation n c) := by unfold rotation; fun_prop
  exact hmaps.closure hcont (isOpen_ball.closure_inter ⟨hx, hxc⟩)

/-- No proper closed subset invariant under strict moves contains an infinite strict orbit. -/
theorem IsMinimalStrictSet.minimal (h : IsMinimalStrictSet n r K) {L : Set ℂ}
    (hL : IsCompact L) (hLK : L ⊆ K) (hinv : ∀ x ∈ L, strictOrbit n r x ⊆ L)
    (hex : ∃ x ∈ L, (strictOrbit n r x).Infinite) : L = K := by
  obtain ⟨x, hx, hxinf⟩ := hex
  exact hLK.antisymm ((h.dense x (hLK hx) hxinf).symm.subset.trans
    (closure_minimal (hinv x hx) hL.isClosed))

/-- Infinite restricted orbits form a closed set containing a dense strict orbit. -/
theorem IsMinimalStrictSet.infinite_restrictedOrbit (hK : IsMinimalStrictSet n r K) (hp : p ∈ K) :
    (restrictedOrbit n r K p).Infinite := by
  obtain ⟨x, hx, hxinf⟩ := hK.exists_infinite
  have hn := hK.order_ne_zero
  have hsub : strictOrbit n r x ⊆ {y : ℂ | (restrictedOrbit n r K y).Infinite} := by
    intro y hy
    have hyinf : (strictOrbit n r y).Infinite := (strictOrbit_eq_of_mem hy).symm ▸ hxinf
    exact hyinf.mono (strictOrbit_subset_restrictedOrbit hn hK.invariant (hK.invariant x hx hy))
  rw [← hK.dense x hx hxinf] at hp
  exact closure_minimal hsub (isClosed_setOf_infinite_restrictedOrbit hn hK.compact.isClosed) hp

/-- A minimal strict set contains a seed outside any countable set whose orbit misses
both boundary circles. -/
theorem IsMinimalStrictSet.exists_boundary_free (h : IsMinimalStrictSet n r K)
    {S : Set ℂ} (hs : S.Countable) :
    ∃ x ∈ K, x ∉ S ∧ Disjoint (orbit n n r r x) (diskBoundary r) := by
  obtain ⟨p, hp, -⟩ := h.exists_infinite
  obtain ⟨x, hx, hxs, hd, -⟩ := exists_boundary_free_of_infinite_restrictedOrbit h.order_ne_zero
    h.compact ⟨p, h.infinite_restrictedOrbit hp⟩ hs
  exact ⟨x, hx, hxs, hd⟩

/-- Every compact set of points with infinite full orbit, invariant under strict moves and
containing an infinite strict orbit, contains a minimal such set. -/
theorem exists_minimalStrictSet_subset (hK : IsCompact K)
    (hinf : ∀ x ∈ K, (orbit n n r r x).Infinite) (hinv : ∀ x ∈ K, strictOrbit n r x ⊆ K)
    (hex : ∃ x ∈ K, (strictOrbit n r x).Infinite) : ∃ L ⊆ K, IsMinimalStrictSet n r L := by
  obtain ⟨x, hx, hxinf⟩ := hex
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit (hinf x hx)⟩
  let P (L : Set ℂ) := ∀ y ∈ L, strictOrbit n r y ⊆ L
  have hP (A : Set (Set ℂ)) (_ : A.Nonempty) (_ : IsChain (· ⊇ ·) A)
      (hA : ∀ L ∈ A, P L) : P (⋂ i : A, i.val) :=
    fun y hy _ hz ↦ mem_iInter.2 fun i ↦ hA i i.2 y (mem_iInter.1 hy i) hz
  obtain ⟨L, hL, hLK, hPL, hres, hmin⟩ :=
    exists_minimal_compact_restrictedOrbit_of_infinite (P := P) hn hK hinv hP
      ⟨x, hxinf.mono (strictOrbit_subset_restrictedOrbit hn hinv hx)⟩
  refine ⟨L, hLK, hL, fun y hy ↦ hinf y (hLK hy), hPL, ?_, ?_⟩
  · obtain ⟨p, hp, -, hd, hpinf⟩ :=
      exists_boundary_free_of_infinite_restrictedOrbit hn hL hres countable_empty
    exact ⟨p, hp, (strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hd).symm ▸ hpinf⟩
  intro y hy hyinf
  let T := closure (strictOrbit n r y)
  have hTL : T ⊆ L := closure_minimal (hPL y hy) hL.isClosed
  have hPT : P T := fun _ hz ↦ strictOrbit_subset_of_mem_closure hn
    (fun _ hw ↦ (strictOrbit_eq_of_mem hw).subset) hz
  rcases eq_or_ssubset_of_subset hTL with he | hlt
  · exact he
  have hT := hL.of_isClosed_subset isClosed_closure hTL
  have hyT : y ∈ T := subset_closure (mem_strictOrbit_self n r y)
  exact (hyinf.mono (strictOrbit_subset_restrictedOrbit hn hPT hyT) (hmin T hT hlt hPT y)).elim

/-- The full infinite-orbit locus is compact. -/
theorem isCompact_setOf_infinite_orbit (n : ℕ) (r : ℝ) :
    IsCompact {x : ℂ | (orbit n n r r x).Infinite} := by
  have hD : IsCompact (diskUnion r r) := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  exact hD.of_isClosed_subset (isClosed_setOf_infinite_orbit n r)
    (setOf_infinite_orbit_subset_diskUnion n r)

/-- Every infinite two-disk group of equal orders and radii admits a minimal strict set. -/
theorem exists_minimalStrictSet (h : Infinite (GG n n r r)) :
    ∃ K : Set ℂ, IsMinimalStrictSet n r K := by
  obtain ⟨x, hx⟩ := infinite_GG_iff_exists_infinite_strictOrbit.1 h
  have hinv : ∀ p ∈ {p : ℂ | (orbit n n r r p).Infinite},
      strictOrbit n r p ⊆ {p : ℂ | (orbit n n r r p).Infinite} := by
    intro p hp q hq
    change (orbit n n r r q).Infinite
    rw [orbit_eq_of_mem (strictOrbit_subset_orbit n r p hq)]
    exact hp
  obtain ⟨K, -, hK⟩ := exists_minimalStrictSet_subset (isCompact_setOf_infinite_orbit n r)
    (fun _ hp ↦ hp) hinv ⟨x, hx.mono (strictOrbit_subset_orbit n r x), hx⟩
  exact ⟨K, hK⟩

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalMoving
import TDCSG.CriticalRadius.DiskStability
import TDCSG.CriticalRadius.MinimalInteriorIsolation

/-!
# Full and strict orbits in moving disk sets

Full orbit invariance of a finite union of intersections of disks with algebraic centers
persists near a transcendental radius. If the original set is minimal for strict moves
and has interior, it stays minimal at nearby larger radii. The enlarged set is exactly
the union of the full orbits meeting the original set, and every such orbit is dense.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- A finite union of finite intersections of closed disks with a common radius. -/
noncomputable def movingDiskSet (T : Finset (Finset ℂ)) (s : ℝ) : Set ℂ :=
  ⋃ B ∈ T, ⋂ a ∈ B, closedBall a s

variable {T U : Finset (Finset ℂ)} {n : ℕ} {r s : ℝ} {K : Set ℂ}

/-- Increasing the common radius enlarges the set. -/
theorem movingDiskSet_mono (T : Finset (Finset ℂ)) : Monotone (movingDiskSet T) := by
  intro r s hrs x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨B, hB, mem_iInter₂.2 fun a ha ↦
    closedBall_subset_closedBall hrs (mem_iInter₂.1 hxB a ha)⟩

/-- A finite union of intersections of closed disks is closed. -/
theorem isClosed_movingDiskSet (T : Finset (Finset ℂ)) (r : ℝ) :
    IsClosed (movingDiskSet T r) :=
  isClosed_biUnion_finset fun _ _ ↦ isClosed_biInter fun _ _ ↦ isClosed_closedBall

private theorem finite_disk_centers (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) :
    (⋃ B ∈ T, (B : Set ℂ)).Finite ∧ ∀ a ∈ ⋃ B ∈ T, (B : Set ℂ), IsAlgebraic ℚ a := by
  refine ⟨T.finite_toSet.biUnion fun B _ ↦ B.finite_toSet, fun a ha ↦ ?_⟩
  obtain ⟨B, hB, haB⟩ := mem_iUnion₂.1 ha
  exact hT B hB a haB

/-- An inclusion between two finite disk formulas with algebraic centers persists
near a transcendental common radius. -/
theorem eventually_movingDiskSet_subset (hr : ¬ IsAlgebraic ℚ r)
    (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) (hU : ∀ B ∈ U, ∀ a ∈ B, IsAlgebraic ℚ a)
    (h : movingDiskSet T r ⊆ movingDiskSet U r) :
    ∀ᶠ s in 𝓝 r, movingDiskSet T s ⊆ movingDiskSet U s := by
  obtain ⟨hfinT, hAlgT⟩ := finite_disk_centers hT
  obtain ⟨hfinU, hAlgU⟩ := finite_disk_centers hU
  have hnear := eventually_disk_patterns_eq hr (hfinT.union hfinU)
    (fun a ha ↦ ha.elim (hAlgT a) (hAlgU a))
  filter_upwards [hnear] with s hs
  intro x hx
  obtain ⟨y, hy⟩ := hs.subset (mem_range_self x)
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
  have hyT : y ∈ movingDiskSet T r := by
    refine mem_iUnion₂.2 ⟨B, hB, mem_iInter₂.2 fun a ha ↦ mem_closedBall.2 ?_⟩
    exact ((Set.ext_iff.mp hy a).mpr ⟨Or.inl (mem_iUnion₂.2 ⟨B, hB, ha⟩),
      mem_closedBall.1 (mem_iInter₂.1 hxB a ha)⟩).2
  obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.1 (h hyT)
  refine mem_iUnion₂.2 ⟨C, hC, mem_iInter₂.2 fun a ha ↦ mem_closedBall.2 ?_⟩
  exact ((Set.ext_iff.mp hy a).mp ⟨Or.inr (mem_iUnion₂.2 ⟨C, hC, ha⟩),
    mem_closedBall.1 (mem_iInter₂.1 hyC a ha)⟩).2

/-- Finite disk formulas with algebraic centers that agree at a transcendental radius
agree throughout some neighborhood of that radius. -/
theorem eventually_movingDiskSet_eq (hr : ¬ IsAlgebraic ℚ r)
    (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) (hU : ∀ B ∈ U, ∀ a ∈ B, IsAlgebraic ℚ a)
    (h : movingDiskSet T r = movingDiskSet U r) :
    ∀ᶠ s in 𝓝 r, movingDiskSet T s = movingDiskSet U s := by
  filter_upwards [eventually_movingDiskSet_subset hr hT hU h.subset,
    eventually_movingDiskSet_subset hr hU hT h.symm.subset] with _ h₁ h₂
  exact h₁.antisymm h₂

/-- Full orbit invariance of a moving disk set with algebraic centers persists near
a transcendental radius. -/
theorem eventually_orbit_subset_movingDiskSet (hn : n ≠ 0) (hr : ¬ IsAlgebraic ℚ r)
    (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a)
    (h : ∀ x ∈ movingDiskSet T r, orbit n n r r x ⊆ movingDiskSet T r) :
    ∀ᶠ s in 𝓝 r, ∀ x ∈ movingDiskSet T s, orbit n n s s x ⊆ movingDiskSet T s := by
  have hnear : ∀ᶠ s in 𝓝 r, ∀ B ∈ T,
      orbitWordHits n s 1 (⋂ a ∈ B, closedBall a s) ⊆ movingDiskSet T s := by
    refine (eventually_all_finset T).2 fun B hB ↦ ?_
    obtain ⟨U, hU, hform⟩ :=
      exists_finite_disk_formula_orbitWordHits_uniform_radius (j := 1) hn B (hT B hB)
    have hsub : movingDiskSet U r ⊆ movingDiskSet T r := by
      rw [movingDiskSet, ← hform]
      rintro x ⟨y, hy, hyB⟩
      have hyx := orbitWordBall_subset_orbit n r 1 x hy
      exact h y (mem_iUnion₂.2 ⟨B, hB, hyB⟩)
        ((orbit_eq_of_mem hyx).symm ▸ mem_orbit_self n n r r x)
    filter_upwards [eventually_movingDiskSet_subset hr hU hT hsub] with s hs
    rw [hform]
    exact hs
  filter_upwards [hnear] with s hs
  have hstep {x y : ℂ} (hx : x ∉ movingDiskSet T s) (hy : y ∈ orbitWordBall n s 1 x) :
      y ∉ movingDiskSet T s := by
    intro hyD
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.1 hyD
    exact hx (hs B hB ⟨y, hy, hyB⟩)
  intro x hx y hy
  by_contra hyD
  have hsub : orbit n n s s y ⊆ (movingDiskSet T s)ᶜ := by
    refine orbit_subset hyD (mem_preserving_of_mapsTo hn (iterate_genA_self hn s) ?_)
      (mem_preserving_of_mapsTo hn (iterate_genB_self hn s) ?_)
    · exact fun z hz ↦ hstep hz (genA_mem_orbitWordBall_succ (m := 0) (Finset.mem_singleton_self z))
    · exact fun z hz ↦ hstep hz (genB_mem_orbitWordBall_succ (m := 0) (Finset.mem_singleton_self z))
  rw [orbit_eq_of_mem hy] at hsub
  exact hsub (mem_orbit_self n n s s x) hx

private theorem eventually_disk_inter_subset_open {B : Finset ℂ} (hK : IsOpen K)
    (hsub : (⋂ a ∈ B, closedBall a r) ⊆ K) :
    ∀ᶠ s in 𝓝 r, (⋂ a ∈ B, closedBall a s) ⊆ K := by
  rcases B.eq_empty_or_nonempty with hB | ⟨b, hb⟩
  · exact Eventually.of_forall fun _ ↦ by simpa [hB] using hsub
  let V (s : ℝ) := ⋂ a ∈ B, closedBall a s
  have hmono : Monotone V := fun _ _ h _ hx ↦ mem_iInter₂.2 fun a ha ↦
    closedBall_subset_closedBall h (mem_iInter₂.1 hx a ha)
  let E := closedBall b (r + 1) \ K
  have hE : IsCompact E := (isCompact_closedBall b (r + 1)).diff hK
  have hdis : Disjoint E (⋂ t : Ioi r, V t) := by
    refine disjoint_left.2 fun x hx hxV ↦ hx.2 (hsub (mem_iInter₂.2 fun a ha ↦ ?_))
    refine mem_closedBall.2 (le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_)
    exact mem_closedBall.1 (mem_iInter₂.1 (mem_iInter.1 hxV ⟨t, ht⟩) a ha)
  obtain ⟨t, ht⟩ := hE.elim_directed_family_closed (fun t : Ioi r ↦ V t)
    (fun _ ↦ isClosed_biInter fun _ _ ↦ isClosed_closedBall) hdis
    (fun u v ↦ ⟨min u v, hmono (min_le_left u v), hmono (min_le_right u v)⟩)
  filter_upwards [eventually_lt_nhds t.2, eventually_lt_nhds (lt_add_one r)] with s hst hs
  intro x hx
  by_contra hxK
  exact disjoint_left.1 ht ⟨mem_iInter₂.1 (hmono hs.le hx) b hb, hxK⟩ (hmono hst.le hx)

/-- Containment in an open set persists when the common radius changes slightly. -/
theorem eventually_movingDiskSet_subset_open (hK : IsOpen K) (h : movingDiskSet T r ⊆ K) :
    ∀ᶠ s in 𝓝 r, movingDiskSet T s ⊆ K := by
  have hnear : ∀ᶠ s in 𝓝 r, ∀ B ∈ T, (⋂ a ∈ B, closedBall a s) ⊆ K :=
    (eventually_all_finset T).2 fun B hB ↦ eventually_disk_inter_subset_open hK
      (fun _ hx ↦ h (mem_iUnion₂.2 ⟨B, hB, hx⟩))
  filter_upwards [hnear] with s hs
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
  exact hs B hB hxB

private theorem disk_inter_subset_interior {B : Finset ℂ} :
    (⋂ a ∈ B, ball a s) ⊆ interior (⋂ a ∈ B, closedBall a s) :=
  interior_maximal (fun _ hx ↦ mem_iInter₂.2 fun a ha ↦
    ball_subset_closedBall (mem_iInter₂.1 hx a ha)) (isOpen_biInter_finset fun _ _ ↦ isOpen_ball)

/-- Strictly increasing the common radius puts the old set in the new interior. -/
theorem movingDiskSet_subset_interior (T : Finset (Finset ℂ)) (hrs : r < s) :
    movingDiskSet T r ⊆ interior (movingDiskSet T s) := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
  have hsub : (⋂ a ∈ B, closedBall a s) ⊆ movingDiskSet T s :=
    fun _ hy ↦ mem_iUnion₂.2 ⟨B, hB, hy⟩
  exact interior_mono hsub (disk_inter_subset_interior (mem_iInter₂.2 fun a ha ↦
    closedBall_subset_ball hrs (mem_iInter₂.1 hxB a ha)))

/-- Near a transcendental radius, every interior point already belongs to the moving
set at some strictly smaller radius. -/
theorem eventually_interior_movingDiskSet_eq (hr : ¬ IsAlgebraic ℚ r)
    (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) :
    ∀ᶠ s in 𝓝 r, interior (movingDiskSet T s) = ⋃ t < s, movingDiskSet T t := by
  obtain ⟨hf, ha⟩ := finite_disk_centers hT
  filter_upwards [eventually_mem_closure_strict_disk_signs hr hf ha] with s hs
  refine Subset.antisymm ?_ (iUnion₂_subset fun t ht ↦ movingDiskSet_subset_interior T ht)
  intro x hx
  obtain ⟨y, hy, hsign⟩ := _root_.mem_closure_iff.1 (hs x) _ isOpen_interior hx
  obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.1 (interior_subset hy)
  have hnear : ∀ᶠ t in 𝓝 s, ∀ a ∈ B, dist x a < t := by
    refine (eventually_all_finset B).2 fun a ha ↦ eventually_gt_nhds (lt_of_not_ge ?_)
    intro hax
    exact ((hsign a (mem_iUnion₂.2 ⟨B, hB, ha⟩)).2 hax).not_ge
      (mem_closedBall.1 (mem_iInter₂.1 hyB a ha))
  have hlt : ∀ᶠ t in 𝓝[<] s, t < s := self_mem_nhdsWithin
  obtain ⟨t, ht, hxB⟩ := (hlt.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  exact mem_iUnion₂.2 ⟨t, ht, mem_iUnion₂.2 ⟨B, hB, mem_iInter₂.2 fun a ha ↦
    mem_closedBall.2 (hxB a ha).le⟩⟩

/-- Near a transcendental radius, the interior of the moving set is dense in it. -/
theorem eventually_closure_interior_movingDiskSet_eq (hr : ¬ IsAlgebraic ℚ r)
    (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) :
    ∀ᶠ s in 𝓝 r, closure (interior (movingDiskSet T s)) = movingDiskSet T s := by
  obtain ⟨hf, ha⟩ := finite_disk_centers hT
  filter_upwards [eventually_mem_closure_strict_disk_signs_of_subsets hr hf ha] with s hs
  refine (closure_minimal interior_subset (isClosed_movingDiskSet T s)).antisymm ?_
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
  have hsub : (⋂ a ∈ B, closedBall a s) ⊆ movingDiskSet T s :=
    fun _ hy ↦ mem_iUnion₂.2 ⟨B, hB, hy⟩
  have hx' := hs B (fun _ ha ↦ mem_iUnion₂.2 ⟨B, hB, ha⟩) ∅ (empty_subset _)
    (disjoint_empty _) x (fun a ha ↦ mem_closedBall.1 (mem_iInter₂.1 hxB a ha))
    (fun _ h ↦ h.elim)
  refine closure_mono ?_ hx'
  exact fun _ hy ↦ interior_mono hsub (disk_inter_subset_interior (mem_iInter₂.2 fun a ha ↦
    mem_ball.2 (hy.1 a ha)))

/-- A fixed bound suffices to reach the original interior throughout the moving set,
at every nearby radius. Interior points can do so at a strictly smaller radius. -/
theorem IsMinimalStrictSet.exists_eventually_movingDiskSet_hits_interior
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty)
    (hr : ¬ IsAlgebraic ℚ r) (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a)
    (he : movingDiskSet T r = K) :
    ∃ j : ℕ, ∀ᶠ s in 𝓝 r, movingDiskSet T s ⊆ orbitWordHits n s j (interior K) ∧
      interior (movingDiskSet T s) ⊆ strictWordHits n s j (interior K) := by
  obtain ⟨A, hA, -, hsub, j, hj⟩ := hK.exists_eq_orbitWordHits_disk_inter hInt hr
  obtain ⟨U, hU, hform⟩ := exists_finite_disk_formula_orbitWordHits_uniform_radius
    (j := j) hK.order_ne_zero A hA
  have heq : movingDiskSet T r = movingDiskSet U r := he.trans (hj.symm.trans (hform r))
  have hhit : ∀ᶠ s in 𝓝 r, movingDiskSet T s ⊆ orbitWordHits n s j (interior K) := by
    filter_upwards [eventually_movingDiskSet_eq hr hT hU heq,
      eventually_disk_inter_subset_open isOpen_interior hsub] with s hs hA
    rw [hs, movingDiskSet, ← hform]
    rintro x ⟨y, hy, hyA⟩
    exact ⟨y, hy, hA hyA⟩
  refine ⟨j, ?_⟩
  filter_upwards [hhit, hhit.eventually_nhds, eventually_interior_movingDiskSet_eq hr hT]
    with s hs hnear hI
  refine ⟨hs, fun x hx ↦ ?_⟩
  obtain ⟨t, ht, hxT⟩ := mem_iUnion₂.1 (hI.subset hx)
  have hlt : ∀ᶠ u in 𝓝[<] s, u < s := self_mem_nhdsWithin
  obtain ⟨u, hu, htu, huT⟩ :=
    (hlt.and (((eventually_gt_nhds ht).and hnear).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u, hu, huT (movingDiskSet_mono T htu.le hxT)⟩

/-- Each orbit meets the frontier of a finite disk formula in only finitely many points.
The disk radius in the formula need not equal the move radius. -/
theorem finite_orbit_inter_frontier_movingDiskSet (n : ℕ) (s : ℝ) (x : ℂ)
    (T : Finset (Finset ℂ)) (r : ℝ) :
    (orbit n n s s x ∩ frontier (movingDiskSet T r)).Finite := by
  have hfin : (⋃ B ∈ T, ⋃ a ∈ B, orbit n n s s x ∩ sphere a r).Finite :=
    T.finite_toSet.biUnion fun B _ ↦ B.finite_toSet.biUnion fun a _ ↦
      finite_orbit_inter_sphere n s x a r
  rw [(isClosed_movingDiskSet T r).frontier_eq]
  refine hfin.subset ?_
  rintro y ⟨hy, hyD, hyI⟩
  obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.1 hyD
  have hsub : (⋂ a ∈ B, closedBall a r) ⊆ movingDiskSet T r :=
    fun _ hz ↦ mem_iUnion₂.2 ⟨B, hB, hz⟩
  have hex : ¬ ∀ a ∈ B, dist y a < r := fun h ↦
    hyI (interior_mono hsub (disk_inter_subset_interior (mem_iInter₂.2 fun a ha ↦
      mem_ball.2 (h a ha))))
  push Not at hex
  obtain ⟨a, ha, hya⟩ := hex
  exact mem_iUnion₂.2 ⟨B, hB, mem_iUnion₂.2 ⟨a, ha, hy,
    mem_sphere.2 ((mem_closedBall.1 (mem_iInter₂.1 hyB a ha)).antisymm hya)⟩⟩

private theorem IsMinimalStrictSet.strictOrbit_dense_of_hits_interior
    (hK : IsMinimalStrictSet n r K) (hr : ¬ IsAlgebraic ℚ r) (hrs : r ≤ s) {D : Set ℂ}
    (hreg : closure (interior D) = D) (hinv : ∀ x ∈ D, strictOrbit n s x ⊆ D)
    (hhit : ∀ x ∈ interior D, (strictOrbit n s x ∩ interior K).Nonempty) :
    ∀ x ∈ interior D, (strictOrbit n s x).Infinite ∧ closure (strictOrbit n s x) = D := by
  intro x hx
  obtain ⟨y, hyx, hyK⟩ := hhit x hx
  have hy := hK.infinite_strictOrbit_of_mem_interior hr hyK
  have hsub : strictOrbit n r y ⊆ strictOrbit n s x := by
    rw [← strictOrbit_eq_of_mem hyx]
    rintro z ⟨t, ht, hz⟩
    exact ⟨t, ht.trans_le hrs, hz⟩
  have hKsub : K ⊆ closure (strictOrbit n s x) :=
    (hK.dense y (interior_subset hyK) hy).symm.subset.trans (closure_mono hsub)
  have hclosed : IsClosed D := hreg ▸ isClosed_closure
  refine ⟨hy.mono hsub, (closure_minimal (hinv x (interior_subset hx)) hclosed).antisymm
    (hreg.symm.subset.trans (closure_minimal ?_ isClosed_closure))⟩
  intro z hz
  obtain ⟨w, hwz, hw⟩ := hhit z hz
  exact strictOrbit_subset_of_mem_closure hK.order_ne_zero
    (fun _ hv ↦ (strictOrbit_eq_of_mem hv).subset) (hKsub (interior_subset hw))
    (mem_strictOrbit_comm.1 hwz)

/-- Any moving disk description of a minimal strict set with interior at a transcendental
radius remains minimal for nearby larger radii. It describes exactly the infinite full
orbits that meet the original set. Each such orbit stays in the moving set and is dense in
it. The strict orbits from its interior are infinite and dense as well. -/
theorem IsMinimalStrictSet.eventually_movingDiskSet_of_ge
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty)
    (hr : ¬ IsAlgebraic ℚ r) (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a)
    (he : movingDiskSet T r = K) :
    ∀ᶠ s in 𝓝[≥] r, let D := movingDiskSet T s
      IsMinimalStrictSet n s D ∧
      D = {x | (orbit n n s s x).Infinite ∧ (orbit n n s s x ∩ K).Nonempty} ∧
      (∀ x ∈ D, orbit n n s s x ⊆ D ∧ closure (orbit n n s s x) = D) ∧
      ∀ x ∈ interior D, (strictOrbit n s x).Infinite ∧ closure (strictOrbit n s x) = D := by
  obtain ⟨j, hhit⟩ := hK.exists_eventually_movingDiskSet_hits_interior hInt hr hT he
  have hsat := eventually_orbit_subset_movingDiskSet hK.order_ne_zero hr hT
    (by rw [he]; exact fun _ ↦ hK.orbit_subset hInt hr)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hhit,
    eventually_nhdsWithin_of_eventually_nhds hsat,
    eventually_nhdsWithin_of_eventually_nhds (eventually_closure_interior_movingDiskSet_eq hr hT)]
    with s hrs hs horb hreg
  let D := movingDiskSet T s
  have hKD : K ⊆ D := he.symm.subset.trans (movingDiskSet_mono T hrs)
  have hinv : ∀ x ∈ D, strictOrbit n s x ⊆ D :=
    fun x hx ↦ (strictOrbit_subset_orbit n s x).trans (horb x hx)
  have hstrict := hK.strictOrbit_dense_of_hits_interior hr hrs hreg hinv (by
    intro x hx
    obtain ⟨t, ht, y, hy, hyK⟩ := hs.2 hx
    exact ⟨y, ⟨t, ht, orbitWordBall_subset_orbit n t j x hy⟩, hyK⟩)
  have heq : D = {x | (orbit n n s s x).Infinite ∧ (orbit n n s s x ∩ K).Nonempty} := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hyI⟩ := hs.1 hx
      have hyx := orbitWordBall_subset_orbit n s j x hy
      have hyK := interior_subset hyI
      exact ⟨(hK.infinite y hyK).mono ((orbit_mono n n hrs hrs y).trans
        (orbit_eq_of_mem hyx).subset), y, hyx, hyK⟩
    · rintro x ⟨-, y, hyx, hyK⟩
      exact horb y (hKD hyK) ((orbit_eq_of_mem hyx).symm ▸ mem_orbit_self n n s s x)
  have hinf : ∀ x ∈ D, (orbit n n s s x).Infinite := fun _ hx ↦ (heq.subset hx).1
  have hD : IsMinimalStrictSet n s D := by
    have hc : IsCompact D := (isCompact_setOf_infinite_orbit n s).of_isClosed_subset
      (isClosed_movingDiskSet T s) (fun x hx ↦ hinf x hx)
    obtain ⟨p, hp⟩ := hInt
    refine ⟨hc, hinf, hinv, ⟨p, hKD (interior_subset hp),
      (hstrict p (interior_mono hKD hp)).1⟩, ?_⟩
    intro x hx hxinf
    have hne : (strictOrbit n s x ∩ interior D).Nonempty := by
      by_contra h
      apply hxinf
      refine (finite_orbit_inter_frontier_movingDiskSet n s x T s).subset ?_
      intro y hy
      exact ⟨strictOrbit_subset_orbit n s x hy, subset_closure (hinv x hx hy),
        fun hyD ↦ h ⟨y, hy, hyD⟩⟩
    obtain ⟨y, hy, hyD⟩ := hne
    rw [← strictOrbit_eq_of_mem hy]
    exact (hstrict y hyD).2
  refine ⟨hD, heq, fun x hx ↦ ⟨horb x hx, ?_⟩, hstrict⟩
  simpa only [D, inter_eq_left.2 (horb x hx)] using hD.closure_orbit_inter_eq hx

end TDCSG.CriticalRadius

end

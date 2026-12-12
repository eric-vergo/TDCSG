/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Algebraicity
public import TDCSG.CriticalRadius.OrbitTransport

/-!
# A split into infinite strict orbits at a transcendental critical radius

If each orbit at a transcendental radius has at most one infinite strict orbit, large finite
orbits at nearby smaller radii remain in finite sets under the rotations at the original radius.
At the critical radius this contradicts the existence of an infinite strict orbit.
-/

@[expose] public section

open Metric Set

namespace TDCSG.CriticalRadius

/-- The moves at `r` from the seed and a finite set land either in the orbit at `s` or in that
finite set. -/
private def Trapped (n : ℕ) (r s : ℝ) (q : ℂ) : Prop :=
  ∃ L : Set ℂ, L.Finite ∧ ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
    MapsTo (diskPerm n c r) (insert q L) (orbit n n s s q ∪ L)

private theorem orbit_subset_of_mapsTo {n : ℕ} {s : ℝ} {q : ℂ} {S : Set ℂ}
    (hn : n ≠ 0) (hq : q ∈ S) (h : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      MapsTo (diskPerm n c s) S S) : orbit n n s s q ⊆ S :=
  orbit_subset hq (mem_preserving_of_mapsTo hn (iterate_genA_self hn s) (h _ (by simp)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn s) (h _ (by simp)))

private theorem exists_trapped_of_notMem_diskBoundary {n : ℕ} {r : ℝ} {p : ℂ}
    (hp : p ∉ diskBoundary r) :
    ∃ δ > 0, ∀ q ∈ ball p δ, ∀ s, r - δ ≤ s → s ≤ r → Trapped n r s q := by
  let m : ℂ → ℝ := fun c ↦ |dist p c - r|
  have hm (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) : 0 < m c := by
    apply abs_pos.2
    exact sub_ne_zero.2 fun heq ↦ hp (mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 heq⟩)
  let δ := min (m leftCenter) (m rightCenter) / 2
  have hδ : 0 < δ := half_pos (lt_min (hm _ (by simp)) (hm _ (by simp)))
  refine ⟨δ, hδ, fun q hq s hsr hs ↦ ⟨∅, finite_empty, ?_⟩⟩
  intro c hc x hx
  have hxq : x = q := by simpa using hx
  subst x
  have hδc : 2 * δ ≤ m c := by
    dsimp [δ]
    rcases hc with rfl | rfl
    · linarith [min_le_left (m leftCenter) (m rightCenter)]
    · linarith [min_le_right (m leftCenter) (m rightCenter)]
  have hdist := abs_dist_sub_le q p c
  have hq' := mem_ball.1 hq
  have heq : diskPerm n c r q = diskPerm n c s q := by
    rw [diskPerm_apply, diskPerm_apply]
    by_cases hpc : dist p c ≤ r
    · have hm' : m c = r - dist p c := by
        change |dist p c - r| = _
        rw [abs_of_nonpos (sub_nonpos.2 hpc), neg_sub]
      have hqs : q ∈ closedBall c s :=
        mem_closedBall.2 (by linarith [le_abs_self (dist q c - dist p c)])
      rw [diskRotation_of_mem hqs, diskRotation_of_mem (closedBall_subset_closedBall hs hqs)]
    · have hm' : m c = dist p c - r := abs_of_nonneg (sub_nonneg.2 (le_of_not_ge hpc))
      have hqr : q ∉ closedBall c r := by
        rw [mem_closedBall, not_le]
        linarith [neg_abs_le (dist q c - dist p c)]
      have hqs : q ∉ closedBall c s := fun h ↦ hqr (closedBall_subset_closedBall hs h)
      rw [diskRotation_of_notMem hqr, diskRotation_of_notMem hqs]
  rw [heq]
  exact Or.inl (apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc) (mem_orbit_self n n s s q))

private theorem exists_trapped_of_finite_sdiff_strictOrbit {n : ℕ} {r : ℝ} {p y : ℂ}
    (hn : n ≠ 0) (F : OrbitTransport n r p) (hy : y ∈ orbit n n r r p)
    (hT : (orbit n n r r p \ strictOrbit n r y).Finite) :
    ∃ δ > 0, ∃ N : ℕ, ∀ q ∈ ball p δ, ∀ s, r - δ ≤ s → s ≤ r →
      (N : ℕ∞) < (orbit n n s s q).encard → Trapped n r s q := by
  classical
  let T := orbit n n r r p \ strictOrbit n r y
  let D := insert p T
  -- The rotations from the seed and the exceptional points can only reach points of `E`.
  let E := D ∪ diskPerm n leftCenter r '' D ∪ diskPerm n rightCenter r '' D
  let H := insert y (E \ T)
  have hD : D.Finite := hT.insert p
  have hDO : D ⊆ orbit n n r r p := insert_subset (mem_orbit_self n n r r p) sdiff_subset
  have hE : E.Finite := (hD.union (hD.image _)).union (hD.image _)
  have hEO : E ⊆ orbit n n r r p := by
    have hstep {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
        diskPerm n c r '' D ⊆ orbit n n r r p := by
      rintro _ ⟨x, hx, rfl⟩
      exact apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc) (hDO hx)
    exact union_subset (union_subset hDO (hstep (by simp))) (hstep (by simp))
  have hH : H.Finite := (hE.subset sdiff_subset).insert y
  have hHB : H ⊆ strictOrbit n r y := by
    refine insert_subset (mem_strictOrbit_self n r y) fun x hx ↦ ?_
    by_contra h
    exact hx.2 ⟨hEO hx.1, h⟩
  let := hH.fintype
  have : Nonempty H := ⟨⟨y, mem_insert _ _⟩⟩
  choose ε hε hεmem using fun x : H ↦ F.eventually_mem_orbit hy (hHB x.2)
  obtain ⟨η, hη, hgap⟩ := exists_radius_add_le_dist_of_finite (r := r) hD
  let δ := min η (Finset.univ.inf' Finset.univ_nonempty ε)
  have hδ : 0 < δ := lt_min hη ((Finset.lt_inf'_iff _).2 fun x _ ↦ hε x)
  refine ⟨δ, hδ, T.ncard, fun q hq s hs hsr hlarge ↦ ?_⟩
  let K := orbit n n s s q
  let L := F.toFun q '' T
  have hL : L.Finite := hT.image _
  -- The transported points of `H` lie in one orbit at `s`.
  have hcommon : F.toFun q '' H ⊆ orbit n n s s (F.toFun q y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hδε : δ ≤ ε ⟨x, hx⟩ :=
      (min_le_right η _).trans (Finset.inf'_le ε (Finset.mem_univ ⟨x, hx⟩))
    exact hεmem ⟨x, hx⟩ q (mem_ball.2 ((mem_ball.1 hq).trans_le hδε)) s
      ((sub_le_sub_left hδε r).trans hs)
  have hstep (t : ℝ) (ht : t ≤ r) {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (diskPerm n c t) (F.toFun q '' D) (L ∪ F.toFun q '' H) := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem {z : ℂ} (hz : z ∈ E) : F.toFun q z ∈ L ∪ F.toFun q '' H := by
      by_cases hzT : z ∈ T
      · exact Or.inl (mem_image_of_mem _ hzT)
      · exact Or.inr (mem_image_of_mem _ (mem_insert_of_mem _ ⟨hz, hzT⟩))
    rw [diskPerm_apply]
    by_cases hqxc : F.toFun q x ∈ closedBall c t
    · have hxc : x ∈ closedBall c r := by
        by_contra h
        have hd := hgap x hx c hc (not_le.1 (mt mem_closedBall.2 h))
        have htri := dist_triangle x (F.toFun q x) c
        rw [dist_comm x (F.toFun q x), F.dist_apply (hDO hx)] at htri
        have hδη : δ ≤ η := min_le_left _ _
        linarith [mem_ball.1 hq, mem_closedBall.1 hqxc]
      rw [diskRotation_of_mem hqxc, ← F.apply_rotation (hDO hx) hc hxc]
      apply hmem
      have hrot : diskPerm n c r x = rotation n c x := by
        rw [diskPerm_apply, diskRotation_of_mem hxc]
      rw [← hrot]
      rcases hc with rfl | rfl
      · exact Or.inl (Or.inr (mem_image_of_mem _ hx))
      · exact Or.inr (mem_image_of_mem _ hx)
    · rw [diskRotation_of_notMem hqxc]
      exact hmem (Or.inl (Or.inl hx))
  have hqD : q ∈ F.toFun q '' D := ⟨p, mem_insert _ _, F.apply_seed q⟩
  -- If `K` misses the transported points of `H`, it stays in the transported exceptional set.
  have hmeet : (K ∩ F.toFun q '' H).Nonempty := by
    by_contra h
    have hout {x : ℂ} (hx : x ∈ K) (hx' : x ∈ L ∪ F.toFun q '' H) : x ∈ L :=
      hx'.resolve_right fun hxH ↦ h ⟨x, hx, hxH⟩
    have hqK := mem_orbit_self n n s s q
    have hqL : q ∈ L := by
      by_cases hpT : p ∈ T
      · exact ⟨p, hpT, F.apply_seed q⟩
      · have hpE : p ∈ E := Or.inl (Or.inl (mem_insert _ _))
        exact (h ⟨q, hqK, p, mem_insert_of_mem _ ⟨hpE, hpT⟩, F.apply_seed q⟩).elim
    have hmaps (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
        MapsTo (diskPerm n c s) (K ∩ L) (K ∩ L) := by
      rintro x ⟨hxK, hxL⟩
      have hx' := apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc) hxK
      exact ⟨hx', hout hx' (hstep s hsr hc (image_mono (subset_insert p T) hxL))⟩
    have hKL : K ⊆ L :=
      (orbit_subset_of_mapsTo (S := K ∩ L) hn ⟨hqK, hqL⟩ hmaps).trans inter_subset_right
    apply hlarge.not_ge
    calc
      K.encard ≤ L.encard := encard_le_encard hKL
      _ ≤ T.encard := encard_image_le _ _
      _ = T.ncard := hT.cast_ncard_eq.symm
  obtain ⟨x, hxK, hxH⟩ := hmeet
  have hHK : F.toFun q '' H ⊆ K := hcommon.trans
    ((orbit_eq_of_mem (hcommon hxH)).symm.trans (orbit_eq_of_mem hxK)).subset
  refine ⟨L, hL, fun c hc x hx ↦ ?_⟩
  have hxD : x ∈ F.toFun q '' D := by
    rcases hx with rfl | hxL
    · exact hqD
    · exact image_mono (subset_insert p T) hxL
  exact (hstep r le_rfl hc hxD).elim Or.inr (fun h ↦ Or.inl (hHK h))

private theorem exists_uniform_trapped {n : ℕ} {r : ℝ}
    (h : ∀ p : ℂ, ∃ δ > 0, ∃ N : ℕ, ∀ q ∈ ball p δ, ∀ s,
      r - δ ≤ s → s ≤ r → (N : ℕ∞) < (orbit n n s s q).encard → Trapped n r s q) :
    ∃ δ > 0, ∃ N : ℕ, ∀ q s, r - δ ≤ s → s ≤ r →
      (N : ℕ∞) < (orbit n n s s q).encard → Trapped n r s q := by
  classical
  choose ε hε N hN using h
  let B := closedBall (0 : ℂ) (|r| + 2)
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨t, ht⟩ := hB.elim_finite_subcover (fun p ↦ ball p (ε p)) (fun _ ↦ isOpen_ball)
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_ball_self (hε p)⟩
  have h0 : (0 : ℂ) ∈ B := mem_closedBall_self (by positivity)
  have htne : t.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.1 (ht h0)
    exact ⟨p, hp⟩
  let δ := t.inf' htne ε
  have hδ : 0 < δ := (Finset.lt_inf'_iff htne).2 fun p _ ↦ hε p
  refine ⟨δ, hδ, max 1 (t.sup N), fun q s hs hsr hlarge ↦ ?_⟩
  have hq : q ∈ B := by
    by_contra hq
    have hsub : orbit n n s s q ⊆ {q} := by
      rintro y ⟨g, hg, rfl⟩
      apply mem_singleton_iff.2 (apply_eq_of_notMem_diskUnion hg ?_)
      intro hq'
      apply hq
      rw [show B = closedBall (0 : ℂ) (|r| + 2) from rfl, mem_closedBall, dist_zero_right]
      have hle := norm_le_of_mem_diskUnion hq'
      rw [max_self] at hle
      linarith [le_abs_self r]
    have hcard : (orbit n n s s q).encard ≤ (1 : ℕ∞) := by simpa using encard_le_encard hsub
    exact hlarge.not_ge (hcard.trans (by exact_mod_cast le_max_left 1 (t.sup N)))
  obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (ht hq)
  have hpδ : δ ≤ ε p := Finset.inf'_le ε hp
  have hNp : N p ≤ max 1 (t.sup N) := (Finset.le_sup hp).trans (le_max_right _ _)
  exact hN p q hpq s ((sub_le_sub_left hpδ r).trans hs) hsr
    ((ENat.natCast_le_natCast.2 hNp).trans_lt hlarge)

private theorem exists_large_orbit_of_infinite_strictOrbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hp : (strictOrbit n r p).Infinite) {t : ℝ} (ht : t < r) (N : ℕ) :
    ∃ s ∈ Ico t r, (N : ℕ∞) < (orbit n n s s p).encard := by
  classical
  have hcard : ((N + 1 : ℕ) : ℕ∞) ≤ (strictOrbit n r p).encard := by
    rw [hp.encard_eq]
    exact le_top
  obtain ⟨f, hf, hinj⟩ := (le_encard_iff_exists_fin_injective _ _).1 hcard
  choose a ha hfa using hf
  let A := Finset.univ.sup' Finset.univ_nonempty a
  have hA : A < r := (Finset.sup'_lt_iff _).2 fun i _ ↦ ha i
  let s := max t A
  refine ⟨s, ⟨le_max_left _ _, max_lt ht hA⟩, ?_⟩
  refine (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self N)).trans_le
    ((le_encard_iff_exists_fin_injective _ _).2 ⟨f, fun i ↦ ?_, hinj⟩)
  have hi : a i ≤ s := (Finset.le_sup' a (Finset.mem_univ i)).trans (le_max_right t A)
  exact orbit_mono n n hi hi p (hfa i)

private theorem finite_orbit_of_forall_trapped {n : ℕ} {r s : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hfin : (orbit n n s s p).Finite)
    (h : ∀ q ∈ orbit n n s s p, Trapped n r s q) : (orbit n n r r p).Finite := by
  classical
  let K := orbit n n s s p
  have : Finite K := hfin
  choose L hL hmaps using fun q : K ↦ h q q.2
  let S := K ∪ ⋃ q : K, L q
  have hS : S.Finite := hfin.union (finite_iUnion hL)
  refine hS.subset (orbit_subset_of_mapsTo hn (S := S) (Or.inl (mem_orbit_self n n s s p)) ?_)
  intro c hc x hx
  have hstep (q : K) {z : ℂ} (hz : z ∈ insert (q : ℂ) (L q)) : diskPerm n c r z ∈ S := by
    rcases hmaps q c hc hz with hzK | hzL
    · exact Or.inl ((orbit_eq_of_mem q.2).subset hzK)
    · exact Or.inr (mem_iUnion.2 ⟨q, hzL⟩)
  rcases hx with hxK | hxL
  · exact hstep ⟨x, hxK⟩ (mem_insert _ _)
  · obtain ⟨q, hq⟩ := mem_iUnion.1 hxL
    exact hstep q (mem_insert_of_mem _ hq)

/-- If the critical radius is transcendental, some full orbit at that radius contains two
disjoint infinite strict orbits rooted on the boundary circles. -/
theorem exists_disjoint_infinite_strictOrbits_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    let r := criticalRadius n
    ∃ x ∈ diskBoundary r, ∃ y ∈ orbit n n r r x ∩ diskBoundary r,
      (strictOrbit n r x).Infinite ∧ (strictOrbit n r y).Infinite ∧
        Disjoint (strictOrbit n r x) (strictOrbit n r y) := by
  classical
  let r := criticalRadius n
  change ∃ x ∈ diskBoundary r, ∃ y ∈ orbit n n r r x ∩ diskBoundary r, _
  by_contra hsplit
  have hn : (infiniteRadii n).Nonempty := by
    by_contra h
    exact hr (isAlgebraic_criticalRadius_of_not_nonempty h)
  have hn₀ := order_ne_zero_of_nonempty hn
  have hlocal (p : ℂ) : ∃ δ > 0, ∃ N : ℕ, ∀ q ∈ ball p δ, ∀ s,
      r - δ ≤ s → s ≤ r → (N : ℕ∞) < (orbit n n s s q).encard → Trapped n r s q := by
    by_cases hp : p ∈ diskBoundary r
    · by_cases hfin : (orbit n n r r p).Finite
      · obtain ⟨δ, hδ, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hfin
        refine ⟨δ, hδ, N, fun q hq s _ hs hlarge ↦ ?_⟩
        exact (hlarge.not_ge (hN q hq s (hs.trans (le_add_of_nonneg_right hδ.le)))).elim
      · have hnosplit : ¬ ∃ x ∈ orbit n n r r p ∩ diskBoundary r,
            ∃ y ∈ orbit n n r r p ∩ diskBoundary r,
              (strictOrbit n r x).Infinite ∧ (strictOrbit n r y).Infinite ∧
                Disjoint (strictOrbit n r x) (strictOrbit n r y) := by
          rintro ⟨x, hx, y, hy, hxy⟩
          exact hsplit ⟨x, hx.2, y, ⟨(orbit_eq_of_mem hx.1).symm.subset hy.1, hy.2⟩, hxy⟩
        obtain ⟨y, hy, _, hT⟩ := exists_finite_sdiff_strictOrbit hn₀ hr hp hfin hnosplit
        obtain ⟨F⟩ := nonempty_orbitTransport hn₀ (not_isAlgebraic_of_mem_diskBoundary hr hp)
        exact exists_trapped_of_finite_sdiff_strictOrbit hn₀ F hy.1 hT
    · obtain ⟨δ, hδ, htrap⟩ := exists_trapped_of_notMem_diskBoundary (n := n) hp
      exact ⟨δ, hδ, 0, fun q hq s hs hsr _ ↦ htrap q hq s hs hsr⟩
  obtain ⟨δ, hδ, N, htrap⟩ := exists_uniform_trapped hlocal
  obtain ⟨p, hp, hpB⟩ := exists_infinite_orbit_on_boundary_criticalRadius hn
  obtain ⟨z, _, hz⟩ := exists_infinite_strictOrbit hn₀ hr hpB hp
  obtain ⟨s, hs, hslarge⟩ := exists_large_orbit_of_infinite_strictOrbit hz (sub_lt_self r hδ) N
  have hfin : (orbit n n s s z).Finite := not_infinite.1 fun h ↦
    not_finite_iff_infinite.2 (infinite_GG_of_infinite_orbit h)
      (finite_GG_of_lt_criticalRadius hs.2)
  refine (hz.mono (strictOrbit_subset_orbit n r z)) (finite_orbit_of_forall_trapped hn₀ hfin ?_)
  intro q hq
  exact htrap q s hs.1 hs.2.le ((orbit_eq_of_mem hq).symm ▸ hslarge)

/-- The critical radius is algebraic if no full orbit at that radius contains two disjoint
infinite strict orbits rooted on the boundary circles. -/
theorem isAlgebraic_criticalRadius_of_no_strictOrbit_split {n : ℕ}
    (h : let r := criticalRadius n
      ¬ ∃ x ∈ diskBoundary r, ∃ y ∈ orbit n n r r x ∩ diskBoundary r,
        (strictOrbit n r x).Infinite ∧ (strictOrbit n r y).Infinite ∧
          Disjoint (strictOrbit n r x) (strictOrbit n r y)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  exact h (exists_disjoint_infinite_strictOrbits_of_not_isAlgebraic_criticalRadius hr)

end TDCSG.CriticalRadius

end

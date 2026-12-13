/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
public import TDCSG.CriticalRadius.OrbitRankGrowth

/-!
# Uniform hitting of open sets by large orbits

Let `U` be open and meet a minimal strict set `K`. For radii sufficiently close to `r` from
below, every sufficiently large orbit contained in `K` reaches `U` in a bounded number of moves.
The proof restricts paths to the compact set of points without a short strict path to `U`.
A decreasing family of such restrictions cannot support infinite orbits all the way to its
intersection, where any infinite strict orbit would have to meet `U` by density.
-/

@[expose] public section

open Complex Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- Seeds reaching `U` in at most `j` moves at some smaller radius. -/
def strictWordHits (n : ℕ) (r : ℝ) (j : ℕ) (U : Set ℂ) : Set ℂ :=
  {x | ∃ s < r, ∃ y ∈ orbitWordBall n s j x, y ∈ U}

variable {n m k : ℕ} {r s : ℝ} {p x y : ℂ} {K U : Set ℂ}

/-- The last step is either redundant or an active rotation from the previous ball. -/
theorem mem_orbitWordBall_succ_iff :
    x ∈ orbitWordBall n r (m + 1) p ↔ x ∈ orbitWordBall n r m p ∨
      ∃ y ∈ orbitWordBall n r m p, ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        y ∈ closedBall c r ∧ rotation n c y = x := by
  classical
  constructor
  · intro hx
    rw [orbitWordBall] at hx
    have hstep {c y : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
        (hy : y ∈ orbitWordBall n r m p) (he : diskRotation n c r y = x) :
        x ∈ orbitWordBall n r m p ∨ ∃ z ∈ orbitWordBall n r m p,
          ∃ d ∈ ({leftCenter, rightCenter} : Set ℂ), z ∈ closedBall d r ∧ rotation n d z = x := by
      by_cases h : y ∈ closedBall c r
      · exact .inr ⟨y, hy, c, hc, h, (diskRotation_of_mem h).symm.trans he⟩
      · rw [diskRotation_of_notMem h] at he
        exact .inl (he ▸ hy)
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact .inl hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hx
      exact hstep (c := leftCenter) (by simp) hy he
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hx
    exact hstep (c := rightCenter) (by simp) hy he
  · rintro (hx | ⟨y, hy, c, hc, hcball, rfl⟩)
    · exact orbitWordBall_mono n r p (Nat.le_succ m) hx
    rw [← diskRotation_of_mem hcball]
    rcases hc with rfl | rfl
    · exact genA_mem_orbitWordBall_succ hy
    · exact genB_mem_orbitWordBall_succ hy

/-- Enlarging the disks preserves reachability with the same length bound. -/
theorem orbitWordBall_mono_radius (hs : s ≤ r) :
    orbitWordBall n s m p ⊆ orbitWordBall n r m p := by
  induction m with
  | zero => simp [orbitWordBall]
  | succ m ih =>
    intro z hz
    rw [mem_orbitWordBall_succ_iff] at hz ⊢
    rcases hz with hz | ⟨w, hw, c, hc, hwc, he⟩
    · exact .inl (ih hz)
    · exact .inr ⟨w, ih hw, c, hc, closedBall_subset_closedBall hs hwc, he⟩

/-- Concatenating two paths adds their length bounds. -/
theorem mem_orbitWordBall_add (hx : x ∈ orbitWordBall n r m p) (hy : y ∈ orbitWordBall n r k x) :
    y ∈ orbitWordBall n r (m + k) p := by
  induction k generalizing y with
  | zero =>
    have he : y = x := Finset.mem_singleton.1 hy
    exact he.symm ▸ hx
  | succ k ih =>
    rw [Nat.add_succ, mem_orbitWordBall_succ_iff]
    rcases mem_orbitWordBall_succ_iff.1 hy with hy | ⟨z, hz, c, hc, hzc, he⟩
    · exact .inl (ih hy)
    · exact .inr ⟨z, ih hz, c, hc, hzc, he⟩

/-- Every orbit point is reached in a finite number of forward moves. -/
theorem exists_mem_orbitWordBall (hn : n ≠ 0) (hx : x ∈ orbit n n r r p) :
    ∃ j : ℕ, x ∈ orbitWordBall n r j p := by
  let S := {x : ℂ | ∃ j : ℕ, x ∈ orbitWordBall n r j p}
  have hp : p ∈ S := ⟨0, Finset.mem_singleton_self p⟩
  refine orbit_subset hp ?_ ?_ hx
  · exact mem_preserving_of_mapsTo hn (iterate_genA_self hn r) fun _ ⟨j, hj⟩ ↦
      ⟨j + 1, genA_mem_orbitWordBall_succ hj⟩
  · exact mem_preserving_of_mapsTo hn (iterate_genB_self hn r) fun _ ⟨j, hj⟩ ↦
      ⟨j + 1, genB_mem_orbitWordBall_succ hj⟩

/-- Paths stay in a restriction if the entire word ball lies there. -/
theorem orbitWordBall_subset_restrictedOrbit (hs : s ≤ r)
    (h : (orbitWordBall n s m p : Set ℂ) ⊆ K) :
    (orbitWordBall n s m p : Set ℂ) ⊆ restrictedOrbit n r K p := by
  induction m with
  | zero =>
    intro z hz
    have he : z = p := Finset.mem_singleton.1 hz
    subst z
    exact RestrictedReach.self (h hz)
  | succ m ih =>
    have hsub : (orbitWordBall n s m p : Set ℂ) ⊆ K :=
      fun _ hx ↦ h (orbitWordBall_mono n s p (Nat.le_succ m) hx)
    intro z hz
    rcases mem_orbitWordBall_succ_iff.1 hz with hz | ⟨w, hw, c, hc, hwc, rfl⟩
    · exact ih hsub hz
    · exact RestrictedReach.step (ih hsub hw) hc (closedBall_subset_closedBall hs hwc) (h hz)

/-- Strict hitting persists when either the radius or the length bound is increased. -/
theorem strictWordHits_mono (hs : s ≤ r) (hm : m ≤ k) :
    strictWordHits n s m U ⊆ strictWordHits n r k U := by
  rintro x ⟨a, ha, y, hy, hyU⟩
  exact ⟨a, ha.trans_le hs, y, orbitWordBall_mono n a x hm hy, hyU⟩

/-- A bounded strict path to an open target persists on an open neighborhood of its seed. -/
theorem isOpen_strictWordHits (n : ℕ) (r : ℝ) (j : ℕ) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (strictWordHits n r j U) := by
  induction j generalizing U with
  | zero =>
    have he : strictWordHits n r 0 U = U := by
      ext x
      constructor
      · rintro ⟨s, -, y, hy, hyU⟩
        exact (Finset.mem_singleton.1 hy : y = x) ▸ hyU
      · exact fun hx ↦ ⟨r - 1, sub_lt_self _ zero_lt_one, x, Finset.mem_singleton_self x, hx⟩
    exact he.symm ▸ hU
  | succ j ih =>
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨s, hs, y, hy, hyU⟩
    rcases mem_orbitWordBall_succ_iff.1 hy with hy | ⟨z, hz, c, hc, hzc, rfl⟩
    · exact ⟨_, strictWordHits_mono le_rfl (Nat.le_succ j), ih hU, s, hs, y, hy, hyU⟩
    let V := ball c r ∩ rotation n c ⁻¹' U
    have hcont : Continuous (rotation n c) := by unfold rotation; fun_prop
    have hV : IsOpen V := isOpen_ball.inter (hU.preimage hcont)
    refine ⟨strictWordHits n r j V, ?_, ih hV, s, hs, z, hz, closedBall_subset_ball hs hzc, hyU⟩
    rintro p ⟨a, ha, w, hw, hwc, hwU⟩
    let t := max a (dist w c)
    refine ⟨t, max_lt ha (mem_ball.1 hwc), rotation n c w, mem_orbitWordBall_succ_iff.2 ?_, hwU⟩
    exact .inr ⟨w, orbitWordBall_mono_radius (le_max_left _ _) hw, c, hc,
      mem_closedBall.2 (le_max_right _ _), rfl⟩

/-- If the intersection of decreasing compact restrictions in a minimal strict set avoids
every strict path to a relatively open target, some restriction has uniformly small orbits. -/
theorem IsMinimalStrictSet.exists_encard_restrictedOrbit_le_of_avoiding
    (hK : IsMinimalStrictSet n r K) (hU : IsOpen U) (hne : (K ∩ U).Nonempty)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Set ℂ}
    (hA : Antitone A) (hc : ∀ i, IsCompact (A i)) (hsub : (⋂ i, A i) ⊆ K)
    (havoid : ∀ x ∈ (⋂ i, A i), Disjoint (strictOrbit n r x) U) :
    ∃ i, ∃ M : ℕ, ∀ x : ℂ, (restrictedOrbit n r (A i) x).encard ≤ M := by
  have hn := hK.order_ne_zero
  by_contra h
  have hd : Directed (· ⊇ ·) A := by
    intro i j
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨k, hA hi, hA hj⟩
  have hinf (i : ι) : ∃ p : ℂ, (restrictedOrbit n r (A i) p).Infinite := by
    by_contra! hfin
    exact h ⟨i, exists_encard_restrictedOrbit_le_of_forall_finite hn (hc i) hfin⟩
  have hcA := hK.compact.of_isClosed_subset (isClosed_iInter fun i ↦ (hc i).isClosed) hsub
  obtain ⟨x, hx, -, hdis, hxi⟩ := exists_boundary_free_of_infinite_restrictedOrbit hn hcA
    (exists_infinite_restrictedOrbit_iInter hn hd hc hinf) countable_empty
  rw [← strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hdis] at hxi
  rw [← hK.dense x (hsub hx) hxi] at hne
  obtain ⟨z, hz, hzU⟩ := (closure_inter_open_nonempty_iff hU).1 hne
  exact disjoint_left.1 (havoid x hx) hz hzU

/-- A single smaller radius and length bound suffice to make the orbits restricted to
points without such a strict path uniformly small. -/
theorem IsMinimalStrictSet.exists_encard_restrictedOrbit_le_sdiff_strictWordHits_lt
    (hK : IsMinimalStrictSet n r K) (hU : IsOpen U) (hne : (K ∩ U).Nonempty) :
    ∃ j M : ℕ, ∃ t < r, ∀ x : ℂ,
      (restrictedOrbit n r (K \ strictWordHits n t j U) x).encard ≤ M := by
  let A (i : ℕ × Iio r) := K \ strictWordHits n i.2 i.1 U
  have hA : Antitone A := fun _ _ hij ↦ sdiff_subset_sdiff_right
    (strictWordHits_mono hij.2 hij.1)
  have hc (i : ℕ × Iio r) : IsCompact (A i) := hK.compact.diff (isOpen_strictWordHits _ _ _ hU)
  have hsub : (⋂ i, A i) ⊆ K :=
    (iInter_subset A (Classical.arbitrary _)).trans sdiff_subset
  have havoid (x : ℂ) (hx : x ∈ ⋂ i, A i) : Disjoint (strictOrbit n r x) U := by
    apply disjoint_left.2
    rintro y ⟨s, hs, hy⟩ hyU
    obtain ⟨m, hm⟩ := exists_mem_orbitWordBall hK.order_ne_zero hy
    obtain ⟨t, hst, ht⟩ := exists_between hs
    exact (mem_iInter.1 hx (m, ⟨t, ht⟩)).2 ⟨s, hst, y, hm, hyU⟩
  obtain ⟨⟨j, t⟩, M, hM⟩ :=
    hK.exists_encard_restrictedOrbit_le_of_avoiding hU hne hA hc hsub havoid
  exact ⟨j, M, t, t.2, hM⟩

/-- Removing the seeds of short strict paths to an open target leaves a restriction with
uniformly small orbits. -/
theorem IsMinimalStrictSet.exists_encard_restrictedOrbit_le_sdiff_strictWordHits
    (hK : IsMinimalStrictSet n r K) (hU : IsOpen U) (hne : (K ∩ U).Nonempty) :
    ∃ j M : ℕ, ∀ x : ℂ, (restrictedOrbit n r (K \ strictWordHits n r j U) x).encard ≤ M := by
  obtain ⟨j, M, t, ht, hM⟩ := hK.exists_encard_restrictedOrbit_le_sdiff_strictWordHits_lt hU hne
  refine ⟨j, M, fun x ↦ (encard_le_encard ?_).trans (hM x)⟩
  exact fun _ hy ↦ RestrictedReach.mono hy (sdiff_subset_sdiff_right
    (strictWordHits_mono ht.le le_rfl))

/-- Every sufficiently large orbit contained in a minimal strict set, at any radius sufficiently
close from below, reaches a given open target in a uniformly bounded number of moves. -/
theorem IsMinimalStrictSet.exists_uniform_orbitWordBall_hit
    (hK : IsMinimalStrictSet n r K) (hU : IsOpen U) (hne : (K ∩ U).Nonempty) :
    ∃ j M : ℕ, ∃ t < r, ∀ s ∈ Icc t r, ∀ x : ℂ, orbit n n s s x ⊆ K →
      ↑M < (orbit n n s s x).encard → ∃ y ∈ orbitWordBall n s j x, y ∈ U := by
  obtain ⟨j, M, t, ht, hM⟩ := hK.exists_encard_restrictedOrbit_le_sdiff_strictWordHits_lt hU hne
  refine ⟨M + j, M, t, ht, fun s hs x hx hcard ↦ ?_⟩
  by_contra h
  have hsub : (orbitWordBall n s M x : Set ℂ) ⊆ K \ strictWordHits n t j U := by
    intro z hz
    refine ⟨hx (orbitWordBall_subset_orbit n s M x hz), ?_⟩
    rintro ⟨a, ha, y, hy, hyU⟩
    exact h ⟨y, mem_orbitWordBall_add hz (orbitWordBall_mono_radius (ha.le.trans hs.1) hy), hyU⟩
  have hle := (encard_le_encard (orbitWordBall_subset_restrictedOrbit hs.2 hsub)).trans (hM x)
  rw [encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] at hle
  exact (lt_card_orbitWordBall_of_lt_encard hK.order_ne_zero hcard).not_ge hle

/-- At a seed with infinite strict orbit, the orbit sizes exceed any prescribed bound for
all sufficiently close radii. -/
theorem eventually_lt_encard_orbit_of_infinite_strictOrbit
    (hp : (strictOrbit n r p).Infinite) (M : ℕ) :
    ∀ᶠ s in 𝓝 r, ↑M < (orbit n n s s p).encard := by
  obtain ⟨T, hT, hfin, hcard⟩ := hp.exists_subset_ncard_eq (M + 1)
  have hsub : ∀ᶠ s in 𝓝 r, ∀ x ∈ T, x ∈ orbit n n s s p := by
    refine hfin.eventually_all.2 fun x hx ↦ ?_
    obtain ⟨a, ha, hxa⟩ := hT hx
    exact (eventually_gt_nhds ha).mono fun s hs ↦ orbit_mono n n hs.le hs.le p hxa
  filter_upwards [hsub] with s hs
  have hlt : ↑M < T.encard := by
    rw [← hfin.cast_ncard_eq, hcard, ENat.natCast_lt_natCast]
    exact Nat.lt_succ_self M
  exact hlt.trans_le (encard_le_encard fun x hx ↦ hs x hx)

/-- For a fixed open target meeting a minimal strict set, one length bound suffices for
all infinite strict orbits in the set to reach the target. -/
theorem IsMinimalStrictSet.exists_strictWordHits_of_infinite
    (hK : IsMinimalStrictSet n r K) (hU : IsOpen U) (hne : (K ∩ U).Nonempty) :
    ∃ j : ℕ, ∀ x ∈ K, (strictOrbit n r x).Infinite → x ∈ strictWordHits n r j U := by
  obtain ⟨j, M, t, ht, h⟩ := hK.exists_uniform_orbitWordBall_hit hU hne
  refine ⟨j, fun x hx hinf ↦ ?_⟩
  have hs : ∀ᶠ s in 𝓝[<] r, t < s ∧ s < r ∧ ↑M < (orbit n n s s x).encard := by
    filter_upwards [(eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin, (eventually_lt_encard_orbit_of_infinite_strictOrbit hinf M).filter_mono
        nhdsWithin_le_nhds] with s hts hsr hcard
    exact ⟨hts, hsr, hcard⟩
  obtain ⟨s, hts, hsr, hcard⟩ := hs.exists
  exact ⟨s, hsr, h s ⟨hts.le, hsr.le⟩ x (fun _ hy ↦ hK.invariant x hx ⟨s, hsr, hy⟩) hcard⟩

end TDCSG.CriticalRadius

end

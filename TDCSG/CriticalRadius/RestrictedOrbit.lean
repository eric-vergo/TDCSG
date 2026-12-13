/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Order.Zorn
public import TDCSG.CriticalRadius.StrictOrbit

/-!
# Minimal compact sets supporting infinite orbits

Reachability in a set permits only active disk rotations whose endpoints stay in the set.
If the two-disk group is infinite, there is a minimal compact set supporting an infinite
restricted orbit. Every restricted orbit in this set meets every nonempty relatively open
subset infinitely often.
-/

@[expose] public section

open Complex Filter Metric Polynomial Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- Reachability by active forward disk rotations whose endpoints stay in `K`. -/
inductive RestrictedReach (n : ℕ) (r : ℝ) (K : Set ℂ) (p : ℂ) : ℂ → Prop
  | self (hp : p ∈ K) : RestrictedReach n r K p p
  | step {x c : ℂ} (hx : RestrictedReach n r K p x)
      (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hxc : x ∈ closedBall c r)
      (hK : rotation n c x ∈ K) : RestrictedReach n r K p (rotation n c x)

/-- The points reachable from `p` by active disk rotations inside `K`. -/
def restrictedOrbit (n : ℕ) (r : ℝ) (K : Set ℂ) (p : ℂ) : Set ℂ :=
  {x | RestrictedReach n r K p x}

/-- The seed of a restricted orbit lies in its restriction set. -/
theorem RestrictedReach.seed_mem {n : ℕ} {r : ℝ} {K : Set ℂ} {p x : ℂ}
    (hx : RestrictedReach n r K p x) : p ∈ K := by
  induction hx with
  | self hp => exact hp
  | step _ _ _ _ ih => exact ih

/-- Every reachable point lies in the restriction set. -/
theorem RestrictedReach.mem {n : ℕ} {r : ℝ} {K : Set ℂ} {p x : ℂ}
    (hx : RestrictedReach n r K p x) : x ∈ K := by
  cases hx with
  | self hp => exact hp
  | step _ _ _ hK => exact hK

/-- Enlarging the restriction set preserves reachability. -/
theorem RestrictedReach.mono {n : ℕ} {r : ℝ} {K L : Set ℂ} {p x : ℂ}
    (hx : RestrictedReach n r K p x) (hKL : K ⊆ L) : RestrictedReach n r L p x := by
  induction hx with
  | self hp => exact .self (hKL hp)
  | step _ hc hxc hK ih => exact .step ih hc hxc (hKL hK)

/-- Restricting the allowed moves gives a subset of the full orbit. -/
theorem restrictedOrbit_subset_orbit (n : ℕ) (r : ℝ) (K : Set ℂ) (p : ℂ) :
    restrictedOrbit n r K p ⊆ orbit n n r r p := by
  intro x hx
  change RestrictedReach n r K p x at hx
  induction hx with
  | self => exact mem_orbit_self _ _ _ _ _
  | step _ hc hxc _ ih =>
    simpa only [diskPerm_apply, diskRotation_of_mem hxc] using
      apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc) ih

/-- Restricting an orbit starting in the disk union to that union preserves the orbit. -/
theorem restrictedOrbit_diskUnion_eq_orbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hp : p ∈ diskUnion r r) :
    restrictedOrbit n r (diskUnion r r) p = orbit n n r r p := by
  refine (restrictedOrbit_subset_orbit n r _ p).antisymm ?_
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (diskPerm n c r) (restrictedOrbit n r (diskUnion r r) p)
        (restrictedOrbit n r (diskUnion r r) p) := by
    intro x hx
    by_cases hxc : x ∈ closedBall c r
    · have hnext := apply_mem_diskUnion (diskPerm_mem_GG_of_mem_centers (n := n) (r := r) hc)
        (RestrictedReach.mem hx)
      rw [diskPerm_apply, diskRotation_of_mem hxc] at hnext ⊢
      exact RestrictedReach.step hx hc hxc hnext
    · rwa [diskPerm_apply, diskRotation_of_notMem hxc]
  exact orbit_subset (RestrictedReach.self hp)
    (mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (hmaps (by simp)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hmaps (by simp)))

/-- Near a point with a finite restricted orbit in a closed set, every reachable
point is the evaluation of one of finitely many invertible algebraic affine maps. -/
theorem exists_eventually_restrictedOrbit_subset_algebraic_affine
    {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ}
    (hn : n ≠ 0) (hK : IsClosed K) (hp : (restrictedOrbit n r K p).Finite) :
    ∃ T : Set (ℂ × ℂ), T.Finite ∧
      (∀ t ∈ T, IsAlgebraic ℚ t.1 ∧ IsAlgebraic ℚ t.2 ∧ t.2 ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, ∀ y ∈ restrictedOrbit n r K q, ∃ t ∈ T, y = t.1 + t.2 * q := by
  classical
  by_cases hpK : p ∉ K
  · refine ⟨∅, finite_empty, by simp, ?_⟩
    filter_upwards [hK.isOpen_compl.mem_nhds hpK] with q hq
    exact fun _ hy ↦ (hq (RestrictedReach.seed_mem hy)).elim
  have hpK' : p ∈ K := not_not.1 hpK
  let R := restrictedOrbit n r K p
  let V : Set ℂ := ↑(nthRootsFinset n (1 : ℂ))
  let C : Set ℂ := {leftCenter, rightCenter}
  let u := Letter.factor n .a
  let f (q : ℂ) (z : ℂ × ℂ) := z.1 + z.2 * (q - p)
  let A (c : ℂ) := closedBall c r ∩ rotation n c ⁻¹' K
  have hA (c : ℂ) : IsClosed (A c) := by
    refine isClosed_closedBall.inter (hK.preimage ?_)
    unfold rotation
    fun_prop
  have hV : V.Finite := Finset.finite_toSet _
  have hRV : (R ×ˢ V).Finite := hp.prod hV
  have hC : C.Finite := (finite_singleton rightCenter).insert leftCenter
  have hguard : ∀ᶠ q in 𝓝 p, ∀ z ∈ R ×ˢ V, ∀ c ∈ C, f q z ∈ A c → z.1 ∈ A c := by
    refine hRV.eventually_all.2 fun z _ ↦ hC.eventually_all.2 fun c _ ↦ ?_
    by_cases hz : z.1 ∈ A c
    · exact Eventually.of_forall fun _ _ ↦ hz
    · have hcont : Continuous (fun q ↦ f q z) := by dsimp [f]; fun_prop
      have hm : p ∈ (fun q ↦ f q z) ⁻¹' (A c)ᶜ := by simpa [f] using hz
      have hq : ∀ᶠ q in 𝓝 p, f q z ∉ A c :=
        ((hA c).isOpen_compl.preimage hcont).mem_nhds hm
      exact hq.mono fun _ hq h ↦ (hq h).elim
  let S := {z ∈ R ×ˢ V | IsAlgebraic ℚ (z.1 - z.2 * p)}
  have hS : S.Finite := hRV.subset fun _ hz ↦ hz.1
  let g (z : ℂ × ℂ) : ℂ × ℂ := (z.1 - z.2 * p, z.2)
  refine ⟨g '' S, hS.image g, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hv : z.2 ∈ nthRootsFinset n (1 : ℂ) := hz.1.2
    exact ⟨hz.2, isAlgebraic_of_pow_eq_one hn ((mem_nthRootsFinset
      (Nat.pos_of_ne_zero hn) _).mp hv), ne_zero_of_mem_nthRootsFinset one_ne_zero hv⟩
  filter_upwards [hguard] with q hq
  have hsub (x : ℂ) (hx : x ∈ restrictedOrbit n r K q) : x ∈ f q '' S := by
    change RestrictedReach n r K q x at hx
    have hn' := Nat.pos_of_ne_zero hn
    have hu : u ∈ nthRootsFinset n (1 : ℂ) :=
      (mem_nthRootsFinset hn' _).2 (exp_rotationAngle_pow_self hn)
    have hualg : IsAlgebraic ℚ u := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
    induction hx with
    | self =>
      have halg : IsAlgebraic ℚ (p - 1 * p) := by
        simpa only [one_mul, sub_self] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
      exact ⟨(p, 1), ⟨⟨RestrictedReach.self hpK', one_mem_nthRootsFinset hn'⟩, halg⟩,
        by simp [f]⟩
    | @step x c _ hc hxc hxK ih =>
      obtain ⟨⟨y, v⟩, hyv, rfl⟩ := ih
      have hy : y ∈ A c := hq (y, v) hyv.1 c hc ⟨hxc, hxK⟩
      have hv : v ∈ nthRootsFinset n (1 : ℂ) := hyv.1.2
      have huv : u * v ∈ V := by
        change u * v ∈ nthRootsFinset n (1 : ℂ)
        simpa only [one_mul] using mul_mem_nthRootsFinset hu hv
      have hcalg := isAlgebraic_of_mem_centers hc
      have hb : IsAlgebraic ℚ (rotation n c y - (u * v) * p) := by
        rw [show rotation n c y - (u * v) * p = c + u * ((y - v * p) - c) by
          dsimp [rotation, u, Letter.factor]
          ring]
        exact hcalg.add (hualg.mul (hyv.2.sub hcalg))
      refine ⟨(rotation n c y, u * v), ⟨⟨RestrictedReach.step hyv.1.1 hc hy.1 hy.2, huv⟩, hb⟩, ?_⟩
      dsimp [f, rotation, u, Letter.factor]
      ring
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hsub x hx
  refine ⟨g z, mem_image_of_mem _ hz, ?_⟩
  dsimp [g, f]
  ring

/-- Near a point with a finite restricted orbit in a closed set, every reachable
point is the evaluation of one of finitely many invertible affine maps. -/
theorem exists_eventually_restrictedOrbit_subset_affine {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ}
    (hn : n ≠ 0) (hK : IsClosed K) (hp : (restrictedOrbit n r K p).Finite) :
    ∃ T : Set (ℂ × ℂ), T.Finite ∧ (∀ t ∈ T, t.2 ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, ∀ y ∈ restrictedOrbit n r K q, ∃ t ∈ T, y = t.1 + t.2 * q := by
  obtain ⟨T, hT, hTalg, hq⟩ := exists_eventually_restrictedOrbit_subset_algebraic_affine hn hK hp
  exact ⟨T, hT, fun t ht ↦ (hTalg t ht).2.2, hq⟩

/-- A finite restricted orbit in a closed set gives a local bound on restricted orbit sizes. -/
theorem exists_eventually_encard_restrictedOrbit_le_of_finite {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ}
    (hn : n ≠ 0) (hK : IsClosed K) (hp : (restrictedOrbit n r K p).Finite) :
    ∃ M : ℕ, ∀ᶠ x in 𝓝 p, (restrictedOrbit n r K x).encard ≤ M := by
  obtain ⟨T, hT, -, hq⟩ := exists_eventually_restrictedOrbit_subset_affine hn hK hp
  refine ⟨T.ncard, ?_⟩
  filter_upwards [hq] with q hq
  let f (t : ℂ × ℂ) := t.1 + t.2 * q
  have hsub : restrictedOrbit n r K q ⊆ f '' T := by
    intro x hx
    obtain ⟨t, ht, he⟩ := hq x hx
    exact ⟨t, ht, he.symm⟩
  exact (encard_le_encard hsub).trans ((encard_image_le f T).trans hT.cast_ncard_eq.ge)

/-- If a restricted orbit in a closed set is finite, nearby restricted orbits are finite. -/
theorem isClosed_setOf_infinite_restrictedOrbit {n : ℕ} {r : ℝ} {K : Set ℂ}
    (hn : n ≠ 0) (hK : IsClosed K) : IsClosed {p : ℂ | (restrictedOrbit n r K p).Infinite} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨M, hM⟩ := exists_eventually_encard_restrictedOrbit_le_of_finite hn hK (not_infinite.1 hp)
  exact hM.mono fun _ hq ↦ not_infinite.2 (finite_of_encard_le_coe hq)

/-- If each restricted orbit in a compact set is finite, their sizes are uniformly bounded. -/
theorem exists_encard_restrictedOrbit_le_of_forall_finite {n : ℕ} {r : ℝ} {S : Set ℂ}
    (hn : n ≠ 0) (hS : IsCompact S) (h : ∀ x : ℂ, (restrictedOrbit n r S x).Finite) :
    ∃ M : ℕ, ∀ x : ℂ, (restrictedOrbit n r S x).encard ≤ M := by
  choose M hM using fun p ↦ exists_eventually_encard_restrictedOrbit_le_of_finite hn hS.isClosed
    (h p)
  obtain ⟨t, -, ht⟩ := hS.elim_nhds_subcover
    (fun p ↦ {x : ℂ | (restrictedOrbit n r S x).encard ≤ M p}) (fun p _ ↦ hM p)
  refine ⟨t.sup M, fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.1 (ht hx)
    exact hpx.trans (by exact_mod_cast Finset.le_sup (f := M) hp)
  · have he : restrictedOrbit n r S x = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ hy ↦ hx (RestrictedReach.seed_mem hy)
    simp [he]

private theorem finite_rotation_images {n : ℕ} {S : Set ℂ} (hS : S.Finite) :
    (⋃ c ∈ ({leftCenter, rightCenter} : Set ℂ), rotation n c '' S).Finite :=
  ((finite_singleton rightCenter).insert leftCenter).biUnion fun c _ ↦ hS.image (rotation n c)

/-- An infinite restricted orbit at a fixed seed persists in the intersection of a nonempty
downward directed family of closed restrictions. -/
theorem infinite_restrictedOrbit_iInter {ι : Type*} [Nonempty ι] {n : ℕ} {r : ℝ}
    {K : ι → Set ℂ} (hdir : Directed (· ⊇ ·) K) (hK : ∀ i, IsClosed (K i)) {p : ℂ}
    (hp : ∀ i, (restrictedOrbit n r (K i) p).Infinite) :
    (restrictedOrbit n r (⋂ i, K i) p).Infinite := by
  intro hfin
  let L := ⋂ i, K i
  let R := restrictedOrbit n r L p
  let C : Set ℂ := {leftCenter, rightCenter}
  let E := (⋃ c ∈ C, rotation n c '' R) \ L
  have hE : E.Finite := (finite_rotation_images hfin).sdiff
  have hd : Disjoint E (⋂ i, K i) := disjoint_sdiff_left
  obtain ⟨i, hi⟩ := hE.isCompact.elim_directed_family_closed K hK hd hdir
  apply hp i
  refine hfin.subset fun x hx ↦ ?_
  change RestrictedReach n r (K i) p x at hx
  induction hx with
  | self =>
    exact RestrictedReach.self <| mem_iInter.2 fun j ↦
      RestrictedReach.seed_mem ((hp j).nonempty.choose_spec)
  | @step x c _ hc hxc hxK ih =>
    have hL : rotation n c x ∈ L := by
      by_contra h
      exact disjoint_left.1 hi
        ⟨mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ ih⟩, h⟩ hxK
    exact RestrictedReach.step ih hc hxc hL

/-- A downward directed family of compact restrictions supporting infinite orbits has a
single seed with an infinite restricted orbit in their intersection. -/
theorem exists_infinite_restrictedOrbit_iInter {ι : Type*} [Nonempty ι] {n : ℕ} {r : ℝ}
    {K : ι → Set ℂ} (hn : n ≠ 0) (hd : Directed (· ⊇ ·) K) (hc : ∀ i, IsCompact (K i))
    (h : ∀ i, ∃ p : ℂ, (restrictedOrbit n r (K i) p).Infinite) :
    ∃ p : ℂ, (restrictedOrbit n r (⋂ i, K i) p).Infinite := by
  let B (i : ι) := {p : ℂ | (restrictedOrbit n r (K i) p).Infinite}
  have hBc (i : ι) : IsClosed (B i) := isClosed_setOf_infinite_restrictedOrbit hn (hc i).isClosed
  have hBd : Directed (· ⊇ ·) B := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := hd i j
    exact ⟨k, fun _ hp ↦ hp.mono fun _ hx ↦ RestrictedReach.mono hx hki,
      fun _ hp ↦ hp.mono fun _ hx ↦ RestrictedReach.mono hx hkj⟩
  have hBcomp (i : ι) : IsCompact (B i) := (hc i).of_isClosed_subset (hBc i)
    fun _ hp ↦ RestrictedReach.seed_mem hp.nonempty.choose_spec
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B hBd h hBcomp hBc
  exact ⟨p, infinite_restrictedOrbit_iInter hd (fun i ↦ (hc i).isClosed) (mem_iInter.1 hp)⟩

/-- Minimize a compact set supporting an infinite restricted orbit while retaining a property
preserved by intersections of nonempty descending chains. -/
theorem exists_minimal_compact_restrictedOrbit_of_infinite {n : ℕ} {r : ℝ} {S : Set ℂ}
    {P : Set ℂ → Prop} (hn : n ≠ 0) (hS : IsCompact S) (hPS : P S)
    (hP : ∀ A : Set (Set ℂ), A.Nonempty → IsChain (· ⊇ ·) A →
      (∀ L ∈ A, P L) → P (⋂ i : A, i.val))
    (h : ∃ p : ℂ, (restrictedOrbit n r S p).Infinite) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ S ∧ P K ∧ (∃ p : ℂ, (restrictedOrbit n r K p).Infinite) ∧
      ∀ L : Set ℂ, IsCompact L → L ⊂ K → P L → ∀ p : ℂ, (restrictedOrbit n r L p).Finite := by
  let F := {K : Set ℂ | IsCompact K ∧ K ⊆ S ∧ P K ∧ ∃ p : ℂ, (restrictedOrbit n r K p).Infinite}
  have hlb (A : Set (Set ℂ)) (hAF : A ⊆ F) (hchain : IsChain (· ⊇ ·) A)
      (hA : A.Nonempty) : ∃ L ∈ F, ∀ K ∈ A, L ⊆ K := by
    let : Nonempty A := hA.to_subtype
    let K : A → Set ℂ := Subtype.val
    have hk (i : A) := hAF i.2
    have hc (i : A) : IsClosed (K i) := (hk i).1.isClosed
    have hd : Directed (· ⊇ ·) K := hchain.directedOn.directed_val
    have hsub : (⋂ i, K i) ⊆ S := (iInter_subset _ (Classical.arbitrary A)).trans
      (hk (Classical.arbitrary A)).2.1
    have hPK := hP A hA hchain (fun _ hi ↦ (hAF hi).2.2.1)
    refine ⟨⋂ i, K i, ⟨hS.of_isClosed_subset (isClosed_iInter hc) hsub, hsub, hPK, ?_⟩,
      fun L hL ↦ iInter_subset K ⟨L, hL⟩⟩
    exact exists_infinite_restrictedOrbit_iInter hn hd (fun i ↦ (hk i).1) (fun i ↦ (hk i).2.2.2)
  obtain ⟨K, _, hK⟩ :=
    zorn_superset_nonempty F (fun A hAF hc ↦ hlb A hAF hc.symm) S ⟨hS, Subset.rfl, hPS, h⟩
  obtain ⟨hcomp, hsub, hPK, hInf⟩ := hK.prop
  refine ⟨K, hcomp, hsub, hPK, hInf, fun L hL hLK hPL p ↦ ?_⟩
  by_contra hp
  exact hLK.not_ge (hK.le_of_le ⟨hL, hLK.subset.trans hsub, hPL, p, hp⟩ hLK.subset)

/-- In a minimal compact set supporting an infinite restricted orbit, that orbit visits each
nonempty relatively open set infinitely often. -/
theorem infinite_restrictedOrbit_inter_of_isOpen {n : ℕ} {r : ℝ} {K U : Set ℂ} {p : ℂ}
    (hK : IsCompact K) (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K →
      ∀ q : ℂ, (restrictedOrbit n r L q).Finite)
    (hp : (restrictedOrbit n r K p).Infinite) (hU : IsOpen U) (hne : (K ∩ U).Nonempty) :
    (restrictedOrbit n r K p ∩ U).Infinite := by
  intro hfin
  let L := K \ U
  let C : Set ℂ := {leftCenter, rightCenter}
  let T := restrictedOrbit n r K p ∩ U
  let A := insert p (⋃ c ∈ C, rotation n c '' T)
  have hA : A.Finite := (finite_rotation_images hfin).insert p
  have hLK : L ⊂ K := by
    refine ssubset_of_subset_not_subset (sdiff_subset : L ⊆ K) ?_
    exact fun h ↦ (h hne.choose_spec.1).2 hne.choose_spec.2
  have hL : IsCompact L := hK.inter_right hU.isClosed_compl
  apply hp
  refine (hfin.union (hA.biUnion fun q _ ↦ hmin L hL hLK q)).subset fun x hx ↦ ?_
  by_cases hxU : x ∈ U
  · exact .inl ⟨hx, hxU⟩
  · refine .inr ?_
    change RestrictedReach n r K p x at hx
    induction hx with
    | self hpK =>
      exact mem_iUnion₂.2 ⟨p, mem_insert _ _, RestrictedReach.self ⟨hpK, hxU⟩⟩
    | @step x c hx hc hxc hxK ih =>
      by_cases hx' : x ∈ U
      · refine mem_iUnion₂.2 ⟨rotation n c x, mem_insert_of_mem _ ?_,
          RestrictedReach.self ⟨hxK, hxU⟩⟩
        exact mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ ⟨hx, hx'⟩⟩
      · obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.1 (ih hx')
        exact mem_iUnion₂.2 ⟨q, hq, RestrictedReach.step hqx hc hxc ⟨hxK, hxU⟩⟩

private theorem infinite_restrictedOrbit_setOf_infinite {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ}
    (hp : (restrictedOrbit n r K p).Infinite) :
    (restrictedOrbit n r {q : ℂ | (restrictedOrbit n r K q).Infinite} p).Infinite := by
  intro hfin
  let B := {q : ℂ | (restrictedOrbit n r K q).Infinite}
  let R := restrictedOrbit n r B p
  let C : Set ℂ := {leftCenter, rightCenter}
  let E := (⋃ c ∈ C, rotation n c '' R) \ B
  have hE : E.Finite := (finite_rotation_images hfin).sdiff
  apply hp
  refine (hfin.union (hE.biUnion fun q hq ↦ not_infinite.1 hq.2)).subset fun x hx ↦ ?_
  change RestrictedReach n r K p x at hx
  induction hx with
  | self => exact .inl (RestrictedReach.self hp)
  | @step x c _ hc hxc hxK ih =>
    rcases ih with hR | hExit
    · by_cases hB : rotation n c x ∈ B
      · exact .inl (RestrictedReach.step hR hc hxc hB)
      · exact .inr (mem_iUnion₂.2 ⟨rotation n c x,
          ⟨mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ hR⟩, hB⟩, RestrictedReach.self hxK⟩)
    · obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.1 hExit
      exact .inr (mem_iUnion₂.2 ⟨q, hq, RestrictedReach.step hqx hc hxc hxK⟩)

/-- Every compact restriction supporting an infinite orbit contains a minimal compact
restriction in which every restricted orbit is infinite. -/
theorem exists_minimal_compact_restrictedOrbit_subset {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {S : Set ℂ} (hS : IsCompact S) (h : ∃ p : ℂ, (restrictedOrbit n r S p).Infinite) :
    ∃ K : Set ℂ, IsCompact K ∧ K.Nonempty ∧ K ⊆ S ∧
      (∀ p ∈ K, (restrictedOrbit n r K p).Infinite) ∧
      ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite := by
  obtain ⟨K, hK, hKS, -, ⟨q, hq⟩, hmin⟩ :=
    exists_minimal_compact_restrictedOrbit_of_infinite (P := fun _ ↦ True) hn hS trivial
      (fun _ _ _ _ ↦ trivial) h
  refine ⟨K, hK, ⟨q, RestrictedReach.seed_mem hq.nonempty.choose_spec⟩, hKS, ?_, fun L hL hLK ↦
    hmin L hL hLK trivial⟩
  let B := {p : ℂ | (restrictedOrbit n r K p).Infinite}
  have hBK : B ⊆ K := fun _ hp ↦ RestrictedReach.seed_mem hp.nonempty.choose_spec
  have hB : IsCompact B :=
    hK.of_isClosed_subset (isClosed_setOf_infinite_restrictedOrbit hn hK.isClosed) hBK
  rcases Set.eq_or_ssubset_of_subset hBK with heq | hlt
  · exact fun x hx ↦ show x ∈ B from heq.symm ▸ hx
  · exact (infinite_restrictedOrbit_setOf_infinite hq (hmin B hB hlt trivial q)).elim

/-- A seed outside both disks has a singleton orbit. -/
theorem setOf_infinite_orbit_subset_diskUnion (n : ℕ) (r : ℝ) :
    {x : ℂ | (orbit n n r r x).Infinite} ⊆ diskUnion r r := by
  intro p hp
  by_contra hpD
  exact hp ((finite_singleton p).subset fun y ⟨g, hg, hy⟩ ↦
    mem_singleton_iff.2 (hy ▸ apply_eq_of_notMem_diskUnion hg hpD))

/-- An infinite group admits a minimal compact set in the two disks with every restricted
orbit infinite. -/
theorem exists_minimal_compact_restrictedOrbit {n : ℕ} {r : ℝ} (h : Infinite (GG n n r r)) :
    ∃ K : Set ℂ, IsCompact K ∧ K.Nonempty ∧ K ⊆ diskUnion r r ∧
      (∀ p ∈ K, (restrictedOrbit n r K p).Infinite) ∧
      ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite := by
  have hn : n ≠ 0 := order_ne_zero_of_nonempty ⟨r, h⟩
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 h
  have hpD := setOf_infinite_orbit_subset_diskUnion n r hp
  have hD : IsCompact (diskUnion r r) := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  exact exists_minimal_compact_restrictedOrbit_subset hn hD
    ⟨p, (restrictedOrbit_diskUnion_eq_orbit hn hpD).symm ▸ hp⟩

end TDCSG.CriticalRadius

end

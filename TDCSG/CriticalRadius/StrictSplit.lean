/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Algebraicity
public import TDCSG.CriticalRadius.BoundaryFreeOrbit
public import TDCSG.CriticalRadius.OrbitTransport

/-!
# Split and collision contacts at the critical radius

For every direction in which the seed of an infinite strict orbit can move, some limiting
boundary contact blocks that motion. The contact has an infinite full orbit, and either
that orbit contains two disjoint infinite strict orbits rooted on the boundary circles or
two distinct reachable frames agree at the contact.
-/

@[expose] public section

open Filter Metric Polynomial Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- The full orbit contains two disjoint infinite strict orbits rooted on the boundary
circles. -/
def HasStrictSplit (n : ℕ) (r : ℝ) (x : ℂ) : Prop :=
  ∃ y ∈ orbit n n r r x ∩ diskBoundary r, ∃ z ∈ orbit n n r r x ∩ diskBoundary r,
    (strictOrbit n r y).Infinite ∧ (strictOrbit n r z).Infinite ∧
      Disjoint (strictOrbit n r y) (strictOrbit n r z)

/-- Moves active in the first coordinate either send the second coordinate into its orbit
at `s` or send the pair into the finite set. -/
private def JointTrapped (n : ℕ) (r s : ℝ) (x y : ℂ) : Prop :=
  ∃ L : Set (ℂ × ℂ), L.Finite ∧ ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
    ∀ z ∈ insert (x, y) L, z.1 ∈ closedBall c r →
      rotation n c z.2 ∈ orbit n n s s y ∨ (rotation n c z.1, rotation n c z.2) ∈ L

private theorem orbit_subset_of_mapsTo {n : ℕ} {s : ℝ} {q : ℂ} {S : Set ℂ}
    (hn : n ≠ 0) (hq : q ∈ S) (h : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      MapsTo (diskPerm n c s) S S) : orbit n n s s q ⊆ S :=
  orbit_subset hq (mem_preserving_of_mapsTo hn (iterate_genA_self hn s) (h _ (by simp)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn s) (h _ (by simp)))

private theorem exists_jointTrapped_of_finite_sdiff_strictOrbit {n : ℕ} {r : ℝ} {p y : ℂ}
    (hn : n ≠ 0) (F : OrbitTransport n r p) (hy : y ∈ orbit n n r r p)
    (hT : (orbit n n r r p \ strictOrbit n r y).Finite) :
    ∃ δ > 0, ∃ N : ℕ, ∀ x ∈ ball p δ, ∀ q ∈ ball p δ, ∀ s, r - δ ≤ s → s ≤ r →
      (N : ℕ∞) < (orbit n n s s q).encard → JointTrapped n r s x q := by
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
  refine ⟨δ, hδ, T.ncard, fun x hx q hq s hs hsr hlarge ↦ ?_⟩
  let K := orbit n n s s q
  let L := F.toFun q '' T
  -- The transported points of `H` lie in one orbit at `s`.
  have hcommon : F.toFun q '' H ⊆ orbit n n s s (F.toFun q y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hδε : δ ≤ ε ⟨x, hx⟩ :=
      (min_le_right η _).trans (Finset.inf'_le ε (Finset.mem_univ ⟨x, hx⟩))
    exact hεmem ⟨x, hx⟩ q (mem_ball.2 ((mem_ball.1 hq).trans_le hδε)) s
      ((sub_le_sub_left hδε r).trans hs)
  have hactive {w z : ℂ} (hw : w ∈ ball p δ) (hz : z ∈ D) {t : ℝ} (ht : t ≤ r)
      {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hzc : F.toFun w z ∈ closedBall c t) : z ∈ closedBall c r := by
    by_contra h
    have hd := hgap z hz c hc (not_le.1 (mt mem_closedBall.2 h))
    have htri := dist_triangle z (F.toFun w z) c
    rw [dist_comm z (F.toFun w z), F.dist_apply (hDO hz)] at htri
    have hδη : δ ≤ η := min_le_left _ _
    linarith [mem_ball.1 hw, mem_closedBall.1 hzc]
  have hrotation {z : ℂ} (hz : z ∈ D) {c : ℂ}
      (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hzc : z ∈ closedBall c r) :
      rotation n c z ∈ E := by
    have hrot : diskPerm n c r z = rotation n c z := by
      rw [diskPerm_apply, diskRotation_of_mem hzc]
    rw [← hrot]
    rcases hc with rfl | rfl
    · exact Or.inl (Or.inr (mem_image_of_mem _ hz))
    · exact Or.inr (mem_image_of_mem _ hz)
  have hstep {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (diskPerm n c s) (F.toFun q '' D) (L ∪ F.toFun q '' H) := by
    rintro _ ⟨z, hz, rfl⟩
    have hmem {w : ℂ} (hw : w ∈ E) : F.toFun q w ∈ L ∪ F.toFun q '' H := by
      by_cases hwT : w ∈ T
      · exact Or.inl (mem_image_of_mem _ hwT)
      · exact Or.inr (mem_image_of_mem _ (mem_insert_of_mem _ ⟨hw, hwT⟩))
    rw [diskPerm_apply]
    by_cases hqzc : F.toFun q z ∈ closedBall c s
    · have hzc := hactive hq hz hsr hc hqzc
      rw [diskRotation_of_mem hqzc, ← F.apply_rotation (hDO hz) hc hzc]
      exact hmem (hrotation hz hc hzc)
    · rw [diskRotation_of_notMem hqzc]
      exact hmem (Or.inl (Or.inl hz))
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
      exact ⟨hx', hout hx' (hstep hc (image_mono (subset_insert p T) hxL))⟩
    have hKL : K ⊆ L :=
      (orbit_subset_of_mapsTo (S := K ∩ L) hn ⟨hqK, hqL⟩ hmaps).trans inter_subset_right
    apply hlarge.not_ge
    calc
      K.encard ≤ L.encard := encard_le_encard hKL
      _ ≤ T.encard := encard_image_le _ _
      _ = T.ncard := hT.cast_ncard_eq.symm
  obtain ⟨w, hwK, hwH⟩ := hmeet
  have hHK : F.toFun q '' H ⊆ K := hcommon.trans
    ((orbit_eq_of_mem (hcommon hwH)).symm.trans (orbit_eq_of_mem hwK)).subset
  let transport : ℂ → ℂ × ℂ := fun z ↦ (F.toFun x z, F.toFun q z)
  refine ⟨transport '' T, hT.image _, fun c hc w hw hwc ↦ ?_⟩
  have hwD : w ∈ transport '' D := by
    rcases hw with rfl | hwL
    · exact ⟨p, mem_insert _ _, Prod.ext (F.apply_seed x) (F.apply_seed q)⟩
    · exact image_mono (subset_insert p T) hwL
  obtain ⟨z, hz, rfl⟩ := hwD
  have hzc := hactive hx hz le_rfl hc hwc
  change rotation n c (F.toFun q z) ∈ K ∨
    (rotation n c (F.toFun x z), rotation n c (F.toFun q z)) ∈ transport '' T
  rw [← F.apply_rotation (hDO hz) hc hzc x, ← F.apply_rotation (hDO hz) hc hzc q]
  by_cases h : rotation n c z ∈ T
  · exact Or.inr (mem_image_of_mem transport h)
  · exact Or.inl (hHK (mem_image_of_mem _ (mem_insert_of_mem _ ⟨hrotation hz hc hzc, h⟩)))

private theorem finite_orbit_of_forall_jointTrapped {n : ℕ} {r s : ℝ} {p q : ℂ}
    (hn : n ≠ 0) (hfin : (orbit n n s s q).Finite)
    (h : ∀ f ∈ reachableFrames n r p, f.1 * q + f.2 ∈ orbit n n s s q →
      JointTrapped n r s (f.1 * p + f.2) (f.1 * q + f.2)) :
    (orbit n n r r p).Finite := by
  classical
  let K := orbit n n s s q
  let eval : ℂ × ℂ → ℂ × ℂ := fun f ↦ (f.1 * p + f.2, f.1 * q + f.2)
  let G := {f ∈ reachableFrames n r p | (eval f).2 ∈ K}
  have hG : G.Finite := by
    let U : Set ℂ := nthRootsFinset n (1 : ℂ)
    refine (((Finset.finite_toSet _ : U.Finite).prod hfin).image
      (fun f ↦ (f.1, f.2 - f.1 * q))).subset ?_
    rintro ⟨u, b⟩ ⟨hf, hq⟩
    have hu : u ∈ U := (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2
      (ReachableFrame.pow_fst_eq_one hf hn)
    exact ⟨(u, u * q + b), ⟨hu, hq⟩, by dsimp; rw [add_sub_cancel_left]⟩
  let : Finite G := hG
  choose L hL hstep using fun f : G ↦ h f f.2.1 f.2.2
  let S := eval '' G ∪ ⋃ f : G, L f
  have hS : S.Finite := (hG.image eval).union (finite_iUnion hL)
  have hmem (f : ℂ × ℂ) (hf : ReachableFrame n r p f) : eval f ∈ S := by
    induction hf with
    | one =>
      refine Or.inl (mem_image_of_mem _ ⟨ReachableFrame.one, ?_⟩)
      simpa [eval, K] using mem_orbit_self n n s s q
    | @step u b c hf hc hpc ih =>
      let g : ℂ × ℂ := (Letter.factor n .a * u, c + Letter.factor n .a * (b - c))
      have hg : ReachableFrame n r p g := .step hf hc hpc
      have heval : eval g = (rotation n c (eval (u, b)).1, rotation n c (eval (u, b)).2) := by
        apply Prod.ext <;> simp only [eval, g, rotation, Letter.factor] <;> ring
      have hclosed (f : G) (hz : eval (u, b) ∈ insert (eval f) (L f)) : eval g ∈ S := by
        rcases hstep f c hc _ hz hpc with hk | hl
        · refine Or.inl (mem_image_of_mem _ ⟨hg, ?_⟩)
          rw [heval]
          exact (orbit_eq_of_mem f.2.2).subset hk
        · exact Or.inr (mem_iUnion.2 ⟨f, heval.symm ▸ hl⟩)
      rcases ih with hh | hh
      · obtain ⟨f, hfG, heq⟩ := hh
        exact hclosed ⟨f, hfG⟩ (mem_insert_iff.2 (Or.inl heq.symm))
      · obtain ⟨f, hfL⟩ := mem_iUnion.1 hh
        exact hclosed f (mem_insert_of_mem _ hfL)
  rw [← image_reachableFrames_eq_orbit hn]
  exact (hS.image Prod.fst).subset (by rintro _ ⟨f, hf, rfl⟩; exact ⟨eval f, hmem f hf, rfl⟩)

private theorem exists_large_orbit_of_infinite_strictOrbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hp : (strictOrbit n r p).Infinite) (v : ℂ) (N : ℕ) :
    ∃ δ > 0, ∀ t ∈ ball (0 : ℝ) δ,
      (N : ℕ∞) < (orbit n n (r - t ^ 2) (r - t ^ 2) (p + t • v)).encard := by
  classical
  have hcard : ((N + 1 : ℕ) : ℕ∞) ≤ (strictOrbit n r p).encard := by
    rw [hp.encard_eq]
    exact le_top
  obtain ⟨f, hf, hinj⟩ := (le_encard_iff_exists_fin_injective _ _).1 hcard
  have hex (i : Fin (N + 1)) : ∃ a < r, ∃ g : ℂ × ℂ,
      ReachableFrame n a p g ∧ g.1 * p + g.2 = f i := by
    obtain ⟨a, ha, hfa⟩ := hf i
    rw [← image_reachableFrames_eq_orbit hn] at hfa
    exact ⟨a, ha, hfa⟩
  choose a ha g hreach hgeq using hex
  choose A _ hA hsupport using fun i ↦ (hreach i).exists_finite_support hn
  let eval (i : Fin (N + 1)) (t : ℝ) := (g i).1 * (p + t • v) + (g i).2
  have heval (i : Fin (N + 1)) : eval i 0 = f i := by simpa [eval] using hgeq i
  have hcontinuous (i : Fin (N + 1)) : Continuous (eval i) := by
    dsimp [eval]
    fun_prop
  have hinj' : ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (fun i ↦ eval i t) := by
    have hne (i j : Fin (N + 1)) : ∀ᶠ t : ℝ in 𝓝 0, i ≠ j → eval i t ≠ eval j t := by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hnij ↦ (hnij h).elim
      have hzero : eval i 0 - eval j 0 ≠ 0 := by
        rw [sub_ne_zero, heval, heval]
        exact hinj.ne h
      exact (((hcontinuous i).sub (hcontinuous j)).continuousAt.eventually_ne
        hzero).mono fun _ ht _ ↦ sub_ne_zero.1 ht
    exact (eventually_all.2 fun i ↦ eventually_all.2 (hne i)).mono
      fun _ ht _ _ he ↦ not_ne_iff.1 fun h ↦ ht _ _ h he
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, eval i t ∈ orbit n n (r - t ^ 2) (r - t ^ 2) (p + t • v) := by
    refine eventually_all.2 fun i ↦ ?_
    let : Finite (A i : Set ℂ) := Finset.finite_toSet _
    have hlocal (z : (A i : Set ℂ)) :
        ∀ᶠ t : ℝ in 𝓝 0, dist (z : ℂ) (p + t • v) < r - t ^ 2 := by
      have hleft : Continuous (fun t : ℝ ↦ dist (z : ℂ) (p + t • v)) := by fun_prop
      have hright : Continuous (fun t : ℝ ↦ r - t ^ 2) := by fun_prop
      exact hleft.continuousAt.eventually_lt hright.continuousAt (by
        simpa using (mem_closedBall.1 (hA i z.2)).trans_lt (ha i))
    exact (eventually_all.2 hlocal).mono fun t ht ↦
      (hsupport i _ _ fun z hz ↦ mem_closedBall.2 (ht ⟨z, hz⟩).le).eval_mem_orbit
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 (hmem.and hinj')
  exact ⟨δ, hδ, fun t ht ↦ (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self N)).trans_le
    ((le_encard_iff_exists_fin_injective _ _).2 ⟨fun i ↦ eval i t, (h ht).1, (h ht).2⟩)⟩

private theorem exists_ball_forall_lt {p : ℂ} {f g : ℂ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f (p, 0) < g (p, 0)) :
    ∃ δ > 0, ∀ x ∈ ball p δ, ∀ t, 0 < t → t < δ → f (x, t) < g (x, t) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt.eventually_lt hg.continuousAt h)
  refine ⟨δ, hδ, fun x hx t ht htδ ↦ hsub ?_⟩
  rw [← ball_prod_same]
  exact ⟨hx, by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ⟩

private theorem dist_add_smul_le {x w c : ℂ} {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    dist (x + t • w) c ≤ (1 - t) * dist x c + t * dist (x + w) c := by
  simp only [dist_eq_norm]
  rw [show x + t • w - c = (1 - t) • (x - c) + t • (x + w - c) by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht₁), Real.norm_of_nonneg ht]

private theorem exists_jointTrapped_of_inward {n : ℕ} {r : ℝ} {p w : ℂ}
    (h : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), dist p c = r → dist (p + w) c < r) :
    ∃ δ > 0, ∀ x ∈ ball p δ, ∀ t, 0 < t → t < δ →
      JointTrapped n r (r - t ^ 2) x (x + t • w) := by
  have hlocal (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      ∃ δ > 0, ∀ x ∈ ball p δ, ∀ t, 0 < t → t < δ → t ≤ 1 →
        x ∈ closedBall c r → x + t • w ∈ closedBall c (r - t ^ 2) := by
    rcases lt_trichotomy (dist p c) r with hlt | heq | hgt
    · let f : ℂ × ℝ → ℝ := fun z ↦ dist (z.1 + z.2 • w) c
      let g : ℂ × ℝ → ℝ := fun z ↦ r - z.2 ^ 2
      obtain ⟨δ, hδ, hsub⟩ := exists_ball_forall_lt (f := f) (g := g)
        (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop) (by simpa [f, g] using hlt)
      exact ⟨δ, hδ, fun x hx t ht htδ _ _ ↦ mem_closedBall.2 (hsub x hx t ht htδ).le⟩
    · let f : ℂ × ℝ → ℝ := fun z ↦ dist (z.1 + w) c
      let g : ℂ × ℝ → ℝ := fun z ↦ r - z.2
      obtain ⟨δ, hδ, hsub⟩ := exists_ball_forall_lt (f := f) (g := g)
        (by dsimp [f]; fun_prop) (by dsimp [g]; fun_prop) (by simpa [f, g] using h c hc heq)
      refine ⟨δ, hδ, fun x hx t ht htδ ht₁ hxc ↦ mem_closedBall.2 ?_⟩
      calc
        dist (x + t • w) c ≤ (1 - t) * dist x c + t * dist (x + w) c :=
          dist_add_smul_le ht.le ht₁
        _ ≤ (1 - t) * r + t * (r - t) := add_le_add
          (mul_le_mul_of_nonneg_left (mem_closedBall.1 hxc) (sub_nonneg.2 ht₁))
          (mul_le_mul_of_nonneg_left (hsub x hx t ht htδ).le ht.le)
        _ = r - t ^ 2 := by ring
    · let g : ℂ × ℝ → ℝ := fun z ↦ dist z.1 c
      obtain ⟨δ, hδ, hsub⟩ := exists_ball_forall_lt (f := fun _ ↦ r) (g := g)
        continuous_const (by dsimp [g]; fun_prop) hgt
      exact ⟨δ, hδ, fun x hx t ht htδ _ hxc ↦ ((hsub x hx t ht htδ).not_ge
        (mem_closedBall.1 hxc)).elim⟩
  obtain ⟨δl, hδl, hl⟩ := hlocal leftCenter (by simp)
  obtain ⟨δr, hδr, hr⟩ := hlocal rightCenter (by simp)
  let δ := min 1 (min δl δr)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδl' : δ ≤ δl := (min_le_right _ _).trans (min_le_left _ _)
  have hδr' : δ ≤ δr := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min one_pos (lt_min hδl hδr), fun x hx t ht htδ ↦
    ⟨∅, finite_empty, fun c hc z hz hzc ↦ Or.inl ?_⟩⟩
  have hz' : z = (x, x + t • w) := by simpa using hz
  subst z
  have hmem : x + t • w ∈ closedBall c (r - t ^ 2) := by
    rcases hc with rfl | rfl
    · exact hl x (ball_subset_ball hδl' hx) t ht (htδ.trans_le hδl')
        (htδ.le.trans hδ₁) hzc
    · exact hr x (ball_subset_ball hδr' hx) t ht (htδ.trans_le hδr')
        (htδ.le.trans hδ₁) hzc
  rw [← diskRotation_of_mem hmem, ← diskPerm_apply]
  exact apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc) (mem_orbit_self _ _ _ _ _)

private theorem near_add_smul_and_radius (p w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball p δ, ∀ t, 0 < t → t < δ →
      x ∈ ball p ε ∧ x + t • w ∈ ball p ε ∧ t ^ 2 ≤ ε := by
  let δ := min 1 (ε / (1 + ‖w‖))
  have hnorm : 0 < 1 + ‖w‖ := by positivity
  have hδε : δ * (1 + ‖w‖) ≤ ε :=
    (le_div_iff₀ hnorm).1 (min_le_right _ _)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hnorm)
  have hδε' : δ ≤ ε := by nlinarith [norm_nonneg w]
  refine ⟨δ, hδ, fun x hx t ht htδ ↦ ⟨ball_subset_ball hδε' hx, mem_ball.2 ?_, ?_⟩⟩
  · have hmove : dist (x + t • w) x = t * ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    calc
      dist (x + t • w) p ≤ t * ‖w‖ + dist x p := by
        simpa only [hmove] using dist_triangle (x + t • w) x p
      _ < δ * ‖w‖ + δ :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right htδ.le (norm_nonneg _)) (mem_ball.1 hx)
      _ ≤ ε := by linarith
  · have ht₁ : t ≤ 1 := htδ.le.trans (min_le_left _ _)
    nlinarith [mul_nonneg ht.le (sub_nonneg.2 ht₁)]

private theorem exists_local_jointTrapped {n : ℕ} {r : ℝ} {p w : ℂ}
    (hn : n ≠ 0)
    (h : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), dist p c = r →
      HasStrictSplit n r p ∨ HasFrameCollision n r p →
      (orbit n n r r p).Infinite → dist (p + w) c < r) :
    ∃ δ > 0, ∃ N : ℕ, ∀ x ∈ ball p δ, ∀ t, 0 < t → t < δ →
      (N : ℕ∞) < (orbit n n (r - t ^ 2) (r - t ^ 2) (x + t • w)).encard →
      JointTrapped n r (r - t ^ 2) x (x + t • w) := by
  by_cases hinward : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      dist p c = r → dist (p + w) c < r
  · obtain ⟨δ, hδ, htrap⟩ := exists_jointTrapped_of_inward (n := n) hinward
    exact ⟨δ, hδ, 0, fun x hx t ht htδ _ ↦ htrap x hx t ht htδ⟩
  have hp : p ∈ diskBoundary r := by
    by_contra hp
    exact hinward fun c hc heq ↦ (hp (mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 heq⟩)).elim
  by_cases hfin : (orbit n n r r p).Finite
  · obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hfin
    obtain ⟨δ, hδ, hδmem⟩ := near_add_smul_and_radius p w hε
    refine ⟨δ, hδ, N, fun x hx t ht htδ hlarge ↦ (hlarge.not_ge (hN _ ?_ _ ?_)).elim⟩
    · exact (hδmem x hx t ht htδ).2.1
    · linarith [sq_nonneg t, hε.le]
  · have hnone : ¬ (HasStrictSplit n r p ∨ HasFrameCollision n r p) :=
      fun hs ↦ hinward fun c hc hpc ↦ h c hc hpc hs hfin
    obtain ⟨y, hy, _, hT⟩ :=
      exists_finite_sdiff_strictOrbit_of_no_disjoint hn hp hfin (fun hs ↦ hnone (.inl hs))
    obtain ⟨F⟩ :=
      nonempty_orbitTransport_of_not_hasFrameCollision hn (fun hc ↦ hnone (.inr hc))
    obtain ⟨ε, hε, N, htrap⟩ := exists_jointTrapped_of_finite_sdiff_strictOrbit hn F hy.1 hT
    obtain ⟨δ, hδ, hδmem⟩ := near_add_smul_and_radius p w hε
    refine ⟨δ, hδ, N, fun x hx t ht htδ hlarge ↦ ?_⟩
    obtain ⟨hx', hq, hsq⟩ := hδmem x hx t ht htδ
    exact htrap x hx' _ hq _ (sub_le_sub_left hsq r) (sub_le_self _ (sq_nonneg t)) hlarge

private theorem exists_uniform_jointTrapped_on_compact {n : ℕ} {r : ℝ} {w : ℂ} {A : Set ℂ}
    (hn : n ≠ 0) (hA : IsCompact A)
    (h : ∀ p ∈ A, ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), dist p c = r →
      HasStrictSplit n r p ∨ HasFrameCollision n r p →
      (orbit n n r r p).Infinite → dist (p + w) c < r) :
    ∃ δ > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ t, 0 < t → t < δ →
      (N : ℕ∞) < (orbit n n (r - t ^ 2) (r - t ^ 2) (x + t • w)).encard →
      JointTrapped n r (r - t ^ 2) x (x + t • w) := by
  classical
  by_cases hne : A.Nonempty
  · choose ε hε N hN using fun p : A ↦ exists_local_jointTrapped hn (h p p.2)
    obtain ⟨B, hB⟩ := hA.elim_finite_subcover (fun p : A ↦ ball (p : ℂ) (ε p))
      (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hε ⟨x, hx⟩)⟩)
    have hBne : B.Nonempty := by
      obtain ⟨p, hp, _⟩ := mem_iUnion₂.1 (hB hne.choose_spec)
      exact ⟨p, hp⟩
    let δ := B.inf' hBne ε
    refine ⟨δ, (Finset.lt_inf'_iff hBne).2 (fun p _ ↦ hε p), B.sup N,
      fun x hx t ht htδ hlarge ↦ ?_⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hB hx)
    exact hN p x hxp t ht (htδ.trans_le (Finset.inf'_le ε hp))
      ((ENat.natCast_le_natCast.2 (Finset.le_sup hp)).trans_lt hlarge)
  · exact ⟨1, one_pos, 0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

/-- Every displacement of a seed with an infinite strict orbit at the critical radius
moves some limiting contact to or beyond its boundary, after applying the common rotation
factor of the reachable points approaching the contact. The contact has an infinite full
orbit and either a strict split or a frame collision. -/
theorem exists_split_or_collision_contact {n : ℕ} {p : ℂ}
    (hp : (strictOrbit n (criticalRadius n) p).Infinite) (v : ℂ) :
    let r := criticalRadius n
    ∃ u : ℂ, u ^ n = 1 ∧
      ∃ x ∈ closure {x | ∃ b : ℂ, ReachableFrame n r p (u, b) ∧ u * p + b = x},
      ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        dist x c = r ∧ r ≤ dist (x + u * v) c ∧
          (HasStrictSplit n r x ∨ HasFrameCollision n r x) ∧ (orbit n n r r x).Infinite := by
  classical
  let r := criticalRadius n
  let A (u : ℂ) := closure {x | ∃ b : ℂ, ReachableFrame n r p (u, b) ∧ u * p + b = x}
  change ∃ u : ℂ, u ^ n = 1 ∧ ∃ x ∈ A u, ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
    dist x c = r ∧ r ≤ dist (x + u * v) c ∧
      (HasStrictSplit n r x ∨ HasFrameCollision n r x) ∧ (orbit n n r r x).Infinite
  by_contra h
  have hpinf := hp.mono (strictOrbit_subset_orbit n r p)
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hpinf⟩
  have hpD : p ∈ diskUnion r r := by
    by_contra hpD
    exact hpinf ((finite_singleton p).subset (by
      rintro _ ⟨g, hg, rfl⟩
      exact mem_singleton_iff.2 (apply_eq_of_notMem_diskUnion hg hpD)))
  have hA (u : ℂ) : IsCompact (A u) := by
    have hD : IsCompact (diskUnion r r) :=
      (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
    refine hD.of_isClosed_subset isClosed_closure (closure_minimal ?_ hD.isClosed)
    rintro _ ⟨b, hf, rfl⟩
    obtain ⟨g, hg, heq⟩ := hf.eval_mem_orbit
    exact heq ▸ apply_mem_diskUnion hg hpD
  let U : Set ℂ := nthRootsFinset n (1 : ℂ)
  have hU (u : U) : (u : ℂ) ^ n = 1 :=
    (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).1 u.2
  have hlocal (u : U) := exists_uniform_jointTrapped_on_compact (w := (u : ℂ) * v)
    hn (hA u) (fun x hx c hc hxc hs hinf ↦ lt_of_not_ge fun hout ↦
      h ⟨u, hU u, x, hx, c, hc, hxc, hout, hs, hinf⟩)
  let : Fintype U := (Finset.finite_toSet _ : U.Finite).fintype
  have : Nonempty U := ⟨⟨1, (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (one_pow _)⟩⟩
  choose ε hε N hN using hlocal
  let δ := Finset.univ.inf' Finset.univ_nonempty ε
  let B := Finset.univ.sup N
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun u _ ↦ hε u
  obtain ⟨η, hη, hlarge⟩ := exists_large_orbit_of_infinite_strictOrbit hn hp v B
  let t := min δ η / 2
  have ht : 0 < t := half_pos (lt_min hδ hη)
  have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ η]
  have htη : t < η := by dsimp [t]; linarith [min_le_right δ η]
  let s := r - t ^ 2
  let q := p + t • v
  have hs : s < r := sub_lt_self _ (pow_pos ht _)
  have hfin : (orbit n n s s q).Finite := not_infinite.1 fun h ↦
    not_finite_iff_infinite.2 (infinite_GG_of_infinite_orbit h) (finite_GG_of_lt_criticalRadius hs)
  refine hpinf (finite_orbit_of_forall_jointTrapped hn hfin fun f hf hfq ↦ ?_)
  let u : U := ⟨f.1, (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2
    (ReachableFrame.pow_fst_eq_one hf hn)⟩
  let x := f.1 * p + f.2
  have hx : x ∈ A u := subset_closure ⟨f.2, hf, rfl⟩
  have heval : f.1 * q + f.2 = x + t • ((u : ℂ) * v) := by
    dsimp [q, x, u]
    ring
  rw [heval]
  refine hN u x hx t ht (htδ.trans_le (Finset.inf'_le ε (Finset.mem_univ u))) ?_
  rw [← heval, orbit_eq_of_mem hfq]
  exact (ENat.natCast_le_natCast.2 (Finset.le_sup (Finset.mem_univ u))).trans_lt
    (hlarge t (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htη))

private theorem exists_split_contact_of_no_boundary_collision {n : ℕ} {p : ℂ}
    (h : ∀ x ∈ diskBoundary (criticalRadius n), n ≠ 0 →
      ¬ HasFrameCollision n (criticalRadius n) x)
    (hp : (strictOrbit n (criticalRadius n) p).Infinite) (v : ℂ) :
    let r := criticalRadius n
    ∃ u : ℂ, u ^ n = 1 ∧
      ∃ x ∈ closure {x | ∃ b : ℂ, ReachableFrame n r p (u, b) ∧ u * p + b = x},
      ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        dist x c = r ∧ r ≤ dist (x + u * v) c ∧ HasStrictSplit n r x := by
  obtain ⟨u, hu, x, hx, c, hc, hxc, hout, hs, hinf⟩ := exists_split_or_collision_contact hp v
  have hn := order_ne_zero_of_nonempty ⟨criticalRadius n, infinite_GG_of_infinite_orbit hinf⟩
  have hxB := mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 hxc⟩
  exact ⟨u, hu, x, hx, c, hc, hxc, hout, hs.resolve_right (h x hxB hn)⟩

/-- At a transcendental critical radius, the limiting contact furnished in every direction
around a seed with an infinite strict orbit has a strict split. -/
theorem exists_split_contact_of_not_isAlgebraic_criticalRadius {n : ℕ} {p : ℂ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (strictOrbit n (criticalRadius n) p).Infinite) (v : ℂ) :
    let r := criticalRadius n
    ∃ u : ℂ, u ^ n = 1 ∧
      ∃ x ∈ closure {x | ∃ b : ℂ, ReachableFrame n r p (u, b) ∧ u * p + b = x},
      ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        dist x c = r ∧ r ≤ dist (x + u * v) c ∧ HasStrictSplit n r x :=
  exists_split_contact_of_no_boundary_collision
    (fun _ hx _ hcollision ↦ hr (hcollision.isAlgebraic_radius hx)) hp v

/-- If the critical radius scaled by half the order is nonintegral, the limiting contact
furnished in every direction around a seed with an infinite strict orbit has a strict split. -/
theorem exists_split_contact_of_not_isIntegral {n : ℕ} {p : ℂ}
    (hr : ¬ IsIntegral ℤ ((n : ℝ) * criticalRadius n / 2))
    (hp : (strictOrbit n (criticalRadius n) p).Infinite) (v : ℂ) :
    let r := criticalRadius n
    ∃ u : ℂ, u ^ n = 1 ∧
      ∃ x ∈ closure {x | ∃ b : ℂ, ReachableFrame n r p (u, b) ∧ u * p + b = x},
      ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        dist x c = r ∧ r ≤ dist (x + u * v) c ∧ HasStrictSplit n r x :=
  exists_split_contact_of_no_boundary_collision
    (fun _ hx hn hcollision ↦ hr (hcollision.isIntegral_radius hn hx)) hp v

private theorem exists_disjoint_infinite_strictOrbits_of_no_boundary_collision {n : ℕ}
    (hn : (infiniteRadii n).Nonempty)
    (h : ∀ x ∈ diskBoundary (criticalRadius n), n ≠ 0 →
      ¬ HasFrameCollision n (criticalRadius n) x) :
    let r := criticalRadius n
    ∃ x ∈ diskBoundary r, ∃ y ∈ orbit n n r r x ∩ diskBoundary r,
      (strictOrbit n r x).Infinite ∧ (strictOrbit n r y).Infinite ∧
        Disjoint (strictOrbit n r x) (strictOrbit n r y) := by
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_strictOrbit.1
    (criticalRadius_mem_infiniteRadii hn)
  obtain ⟨_, _, _, _, _, _, _, _, hsplit⟩ :=
    exists_split_contact_of_no_boundary_collision h hp 0
  obtain ⟨x, hx, y, hy, hxy⟩ := hsplit
  exact ⟨x, hx.2, y, ⟨(orbit_eq_of_mem hx.1).symm.subset hy.1, hy.2⟩, hxy⟩

/-- If the critical radius is transcendental, some full orbit at that radius contains two
disjoint infinite strict orbits rooted on the boundary circles. -/
theorem exists_disjoint_infinite_strictOrbits_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    let r := criticalRadius n
    ∃ x ∈ diskBoundary r, ∃ y ∈ orbit n n r r x ∩ diskBoundary r,
      (strictOrbit n r x).Infinite ∧ (strictOrbit n r y).Infinite ∧
        Disjoint (strictOrbit n r x) (strictOrbit n r y) := by
  have hn : (infiniteRadii n).Nonempty := by
    by_contra h
    exact hr (isAlgebraic_criticalRadius_of_not_nonempty h)
  exact exists_disjoint_infinite_strictOrbits_of_no_boundary_collision hn
    (fun _ hx _ hcollision ↦ hr (hcollision.isAlgebraic_radius hx))

/-- If the critical radius scaled by half the order is nonintegral, some full orbit at the
critical radius contains two disjoint infinite strict orbits rooted on the boundary circles. -/
theorem exists_disjoint_infinite_strictOrbits_of_not_isIntegral {n : ℕ}
    (hr : ¬ IsIntegral ℤ ((n : ℝ) * criticalRadius n / 2)) :
    let r := criticalRadius n
    ∃ x ∈ diskBoundary r, ∃ y ∈ orbit n n r r x ∩ diskBoundary r,
      (strictOrbit n r x).Infinite ∧ (strictOrbit n r y).Infinite ∧
        Disjoint (strictOrbit n r x) (strictOrbit n r y) := by
  have hn : (infiniteRadii n).Nonempty := by
    by_contra h
    exact hr (by simpa [criticalRadius_eq_zero_of_not_nonempty h] using
      (isIntegral_zero : IsIntegral ℤ (0 : ℝ)))
  exact exists_disjoint_infinite_strictOrbits_of_no_boundary_collision hn
    (fun _ hx hn hcollision ↦ hr (hcollision.isIntegral_radius hn hx))

/-- In the absence of strict splits, an attained critical radius has a boundary frame
collision. Consequently, the scaled radius is integral and the square of the radius is in
the rotation field. -/
theorem integral_and_sq_mem_cyclotomicField_of_no_strictSplit {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) (h : ∀ x, ¬ HasStrictSplit n (criticalRadius n) x) :
    IsIntegral ℤ ((n : ℝ) * criticalRadius n / 2) ∧
      (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_strictOrbit.1
    (criticalRadius_mem_infiniteRadii hn)
  obtain ⟨_, _, x, _, c, hc, hxc, _, hs, _⟩ := exists_split_or_collision_contact hp 0
  have hx := mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 hxc⟩
  have hcollision := hs.resolve_left (h x)
  exact ⟨hcollision.isIntegral_radius (order_ne_zero_of_nonempty hn) hx,
    hcollision.sq_radius_mem_cyclotomicField hx⟩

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

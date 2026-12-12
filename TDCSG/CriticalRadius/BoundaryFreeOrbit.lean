/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TDCSG.CriticalRadius.RestrictedOrbit

/-!
# Infinite orbits avoiding the boundary

Every infinite two-disk group has uncountably many seeds of infinite orbits disjoint from both
boundary circles. In a minimal compact set supporting an infinite restricted orbit, the Baire
category theorem lets us avoid every circle of radius `r` with an algebraic center. Each boundary
hit pulls back to such a circle through the seed.
-/

@[expose] public section

open Complex Metric Polynomial Set

namespace TDCSG.CriticalRadius

private theorem finite_algebraic_inter_sphere {p : ℂ} {r : ℝ} (hp : ¬ IsAlgebraic ℚ p) :
    ({a : ℂ | IsAlgebraic ℚ a} ∩ sphere p r).Finite := by
  classical
  let S := {a : ℂ | IsAlgebraic ℚ a} ∩ sphere p r
  change S.Finite
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    by_cases hsecond : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hsecond
      refine ((finite_singleton b).insert a).subset fun c hc ↦ ?_
      by_contra h
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
      exact hp (isAlgebraic_center_of_three_points ha.1 hb.1 hc.1 hba.symm
        (Ne.symm h.1) (Ne.symm h.2) ha.2 hb.2 hc.2)
    · refine (finite_singleton a).subset fun b hb ↦ ?_
      exact mem_singleton_iff.2 (not_ne_iff.1 fun h ↦ hsecond ⟨b, hb, h⟩)
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact finite_empty

private theorem exists_pullback_of_mem_orbit_sphere {n : ℕ} {r : ℝ} {p a y : ℂ}
    (hn : n ≠ 0) (ha : IsAlgebraic ℚ a) (hy : y ∈ orbit n n r r p) (hya : y ∈ sphere a r) :
    ∃ u d : ℂ, u ^ n = 1 ∧ IsAlgebraic ℚ d ∧ d ∈ sphere p r ∧ y = a + u * (p - d) := by
  rw [← image_reachableFrames_eq_orbit hn] at hy
  obtain ⟨⟨u, b⟩, hf, rfl⟩ := hy
  have hu := ReachableFrame.pow_fst_eq_one hf hn
  have hunorm := norm_eq_one_of_pow_eq_one hu hn
  have hune : u ≠ 0 := by
    intro h
    simp [h] at hunorm
  refine ⟨u, (a - b) / u, hu, ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (ha.sub (ReachableFrame.isAlgebraic_snd hf hn)).mul (isAlgebraic_of_pow_eq_one hn hu).inv
  · rw [mem_sphere, dist_comm, ← dist_affine_eq_dist_pullback hunorm]
    exact mem_sphere.1 hya
  · dsimp
    rw [mul_sub, mul_div_cancel₀ _ hune]
    ring

/-- The orbit of a transcendental seed meets a circle with algebraic center in finitely many
points. -/
theorem finite_orbit_inter_sphere_of_not_isAlgebraic {n : ℕ} {r : ℝ} {p a : ℂ}
    (hn : n ≠ 0) (hp : ¬ IsAlgebraic ℚ p) (ha : IsAlgebraic ℚ a) :
    (orbit n n r r p ∩ sphere a r).Finite := by
  let S := {d : ℂ | IsAlgebraic ℚ d} ∩ sphere p r
  let U : Set ℂ := ↑(nthRootsFinset n (1 : ℂ))
  have hfin : (U ×ˢ S).Finite := (Finset.finite_toSet _).prod (finite_algebraic_inter_sphere hp)
  refine (hfin.image fun z ↦ a + z.1 * (p - z.2)).subset fun y ⟨hy, hya⟩ ↦ ?_
  obtain ⟨u, d, hu, hd, hdp, rfl⟩ := exists_pullback_of_mem_orbit_sphere hn ha hy hya
  exact ⟨(u, d), ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 hu, hd, hdp⟩, rfl⟩

private theorem dense_preimage_compl_of_finite_restrictedOrbit_inter {n : ℕ} {r : ℝ}
    {K T : Set ℂ} {p : ℂ} (hK : IsCompact K)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ q : ℂ, (restrictedOrbit n r L q).Finite)
    (hp : (restrictedOrbit n r K p).Infinite) (hfin : (restrictedOrbit n r K p ∩ T).Finite) :
    Dense ((Subtype.val : K → ℂ) ⁻¹' Tᶜ) := by
  refine dense_iff_inter_open.2 fun U hU hne ↦ ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨x, hx⟩ := hne
  have hhit := infinite_restrictedOrbit_inter_of_isOpen hK hmin hp hV ⟨x, x.2, hx⟩
  obtain ⟨y, hy, hyT⟩ := (hhit.sdiff hfin).nonempty
  exact ⟨⟨y, RestrictedReach.mem hy.1⟩, hy.2, fun h ↦ hyT ⟨hy.1, h⟩⟩

private theorem exists_mem_avoiding_circles {n : ℕ} {r : ℝ} {K S : Set ℂ}
    (hn : n ≠ 0) (hK : IsCompact K) (hKne : K.Nonempty)
    (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ q : ℂ, (restrictedOrbit n r L q).Finite)
    (hS : S.Countable) :
    ∃ p ∈ K, p ∉ S ∧ ∀ a : ℂ, IsAlgebraic ℚ a → p ∉ sphere a r := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let : Nonempty K := hKne.to_subtype
  let A := {a : ℂ | IsAlgebraic ℚ a}
  let : Countable A := (Algebraic.countable ℚ ℂ).to_subtype
  let : Countable S := hS.to_subtype
  have hsingle (a : ℂ) : Dense ((Subtype.val : K → ℂ) ⁻¹' ({a} : Set ℂ)ᶜ) :=
    dense_preimage_compl_of_finite_restrictedOrbit_inter hK hmin (hinf _ hKne.choose_spec)
      ((finite_singleton a).subset inter_subset_right)
  have hsingleOpen (a : ℂ) : IsOpen ((Subtype.val : K → ℂ) ⁻¹' ({a} : Set ℂ)ᶜ) :=
    isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨q, hq⟩ := (dense_iInter_of_isOpen (fun a : A ↦ hsingleOpen a)
    (fun a : A ↦ hsingle a)).nonempty
  have hqalg : ¬ IsAlgebraic ℚ (q : ℂ) := fun h ↦ (mem_iInter.1 hq ⟨q, h⟩) rfl
  let T (i : A ⊕ S) : Set ℂ :=
    match i with
    | .inl a => sphere a r
    | .inr s => {(s : ℂ)}
  have hOpen (i : A ⊕ S) : IsOpen ((Subtype.val : K → ℂ) ⁻¹' (T i)ᶜ) := by
    cases i with
    | inl => exact isClosed_sphere.isOpen_compl.preimage continuous_subtype_val
    | inr s => exact hsingleOpen s
  have hDense (i : A ⊕ S) : Dense ((Subtype.val : K → ℂ) ⁻¹' (T i)ᶜ) := by
    cases i with
    | inl a =>
      refine dense_preimage_compl_of_finite_restrictedOrbit_inter hK hmin (hinf q q.2) ?_
      exact (finite_orbit_inter_sphere_of_not_isAlgebraic hn hqalg a.2).subset
        (inter_subset_inter_left _ (restrictedOrbit_subset_orbit n r K q))
    | inr s => exact hsingle s
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen hOpen hDense).nonempty
  exact ⟨p, p.2, fun h ↦ (mem_iInter.1 hp (.inr ⟨p, h⟩)) rfl,
    fun a ha ↦ mem_iInter.1 hp (.inl ⟨a, ha⟩)⟩

/-- An infinite group has uncountably many seeds whose full orbit is infinite and disjoint
from both boundary circles. -/
theorem uncountable_infinite_orbit_disjoint_diskBoundary {n : ℕ} {r : ℝ}
    (h : Infinite (GG n n r r)) :
    ¬ {p : ℂ | (orbit n n r r p).Infinite ∧
      Disjoint (orbit n n r r p) (diskBoundary r)}.Countable := by
  intro hS
  have hn : n ≠ 0 := order_ne_zero_of_nonempty ⟨r, h⟩
  obtain ⟨K, hK, hKne, _, hinf, hmin⟩ := exists_minimal_compact_restrictedOrbit h
  obtain ⟨p, hp, hpS, hpA⟩ := exists_mem_avoiding_circles hn hK hKne hinf hmin hS
  refine hpS ⟨(hinf p hp).mono (restrictedOrbit_subset_orbit n r K p), ?_⟩
  refine disjoint_left.2 fun y hy hyB ↦ ?_
  obtain ⟨a, ha, hya⟩ := mem_diskBoundary_iff.1 hyB
  obtain ⟨_, d, _, hd, hdp, _⟩ :=
    exists_pullback_of_mem_orbit_sphere hn (isAlgebraic_of_mem_centers ha) hy hya
  apply hpA d hd
  rw [mem_sphere, dist_comm]
  exact mem_sphere.1 hdp

/-- When an orbit avoids the two boundary circles, all its moves are strict. -/
theorem strictOrbit_eq_orbit_of_disjoint_diskBoundary {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hp : Disjoint (orbit n n r r p) (diskBoundary r)) :
    strictOrbit n r p = orbit n n r r p := by
  refine (strictOrbit_subset_orbit n r p).antisymm ?_
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (diskPerm n c r) (strictOrbit n r p) (strictOrbit n r p) := by
    intro x hx
    rw [diskPerm_apply]
    by_cases hxc : x ∈ closedBall c r
    · rw [diskRotation_of_mem hxc]
      have hxs : x ∉ sphere c r := fun hs ↦ disjoint_left.1 hp
        (strictOrbit_subset_orbit n r p hx) (mem_diskBoundary_iff.2 ⟨c, hc, hs⟩)
      have hxball : x ∈ ball c r :=
        mem_ball.2 ((mem_closedBall.1 hxc).lt_of_ne fun heq ↦ hxs (mem_sphere.2 heq))
      exact (strictOrbit_eq_of_mem hx).subset (rotation_mem_strictOrbit_of_mem_ball hc hxball)
    · rwa [diskRotation_of_notMem hxc]
  exact orbit_subset (mem_strictOrbit_self n r p)
    (mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (hmaps (by simp)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hmaps (by simp)))

/-- An infinite two-disk group has uncountably many seeds with infinite strict orbits. -/
theorem uncountable_infinite_strictOrbit {n : ℕ} {r : ℝ} (h : Infinite (GG n n r r)) :
    ¬ {p : ℂ | (strictOrbit n r p).Infinite}.Countable := by
  intro hS
  have hn : n ≠ 0 := order_ne_zero_of_nonempty ⟨r, h⟩
  exact uncountable_infinite_orbit_disjoint_diskBoundary h
    (hS.mono fun p hp ↦ by
      change (strictOrbit n r p).Infinite
      rw [strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hp.2]
      exact hp.1)

/-- An equal-order, equal-radius two-disk group is infinite exactly when it has an infinite
strict orbit. -/
theorem infinite_GG_iff_exists_infinite_strictOrbit {n : ℕ} {r : ℝ} :
    Infinite (GG n n r r) ↔ ∃ p : ℂ, (strictOrbit n r p).Infinite := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ infinite_GG_of_infinite_orbit
    (hp.mono (strictOrbit_subset_orbit n r p))⟩
  by_contra! h
  exact uncountable_infinite_strictOrbit ‹Infinite (GG n n r r)›
    (countable_empty.mono fun p hp ↦ (hp (h p)).elim)

end TDCSG.CriticalRadius

end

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

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- Each boundary hit pulls back to a point on a circle with an algebraic center. -/
theorem exists_pullback_of_mem_orbit_sphere {n : ℕ} {r : ℝ} {p a y : ℂ}
    (hn : n ≠ 0) (ha : IsAlgebraic ℚ a) (hy : y ∈ orbit n n r r p) (hya : y ∈ sphere a r) :
    ∃ d : ℂ, IsAlgebraic ℚ d ∧ p ∈ sphere d r := by
  rw [← image_reachableFrames_eq_orbit hn] at hy
  obtain ⟨⟨u, b⟩, hf, rfl⟩ := hy
  have hu := ReachableFrame.pow_fst_eq_one hf hn
  refine ⟨(a - b) / u, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (ha.sub (ReachableFrame.isAlgebraic_snd hf hn)).mul (isAlgebraic_of_pow_eq_one hn hu).inv
  · rw [mem_sphere, ← dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one hu hn)]
    exact mem_sphere.1 hya

-- Preserve the public hypothesis names for callers using named arguments.
set_option linter.unusedVariables false in
/-- The orbit of a transcendental seed meets a circle with algebraic center in finitely many
points. -/
theorem finite_orbit_inter_sphere_of_not_isAlgebraic {n : ℕ} {r : ℝ} {p a : ℂ}
    (hn : n ≠ 0) (hp : ¬ IsAlgebraic ℚ p) (ha : IsAlgebraic ℚ a) :
    (orbit n n r r p ∩ sphere a r).Finite :=
  finite_orbit_inter_sphere n r p a r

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

/-- A minimal compact restriction supporting an infinite orbit contains seeds outside
any countable set and off all circles of radius `r` with algebraic centers. -/
theorem exists_mem_avoiding_circles {n : ℕ} {r : ℝ} {K S : Set ℂ}
    (hK : IsCompact K) (hKne : K.Nonempty)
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
      refine dense_preimage_compl_of_finite_restrictedOrbit_inter hK hmin
        (hinf _ hKne.choose_spec) ?_
      exact (finite_orbit_inter_sphere n r hKne.choose a r).subset
        (inter_subset_inter_left _ (restrictedOrbit_subset_orbit n r K hKne.choose))
    | inr s => exact hsingle s
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen hOpen hDense).nonempty
  exact ⟨p, p.2, fun h ↦ (mem_iInter.1 hp (.inr ⟨p, h⟩)) rfl,
    fun a ha ↦ mem_iInter.1 hp (.inl ⟨a, ha⟩)⟩

/-- Avoiding all circles of radius `r` with algebraic centers rules out a boundary hit. -/
theorem disjoint_diskBoundary_of_avoiding_circles {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hp : ∀ a : ℂ, IsAlgebraic ℚ a → p ∉ sphere a r) :
    Disjoint (orbit n n r r p) (diskBoundary r) := by
  refine disjoint_left.2 fun y hy hyB ↦ ?_
  obtain ⟨a, ha, hya⟩ := mem_diskBoundary_iff.1 hyB
  obtain ⟨d, hd, hdp⟩ :=
    exists_pullback_of_mem_orbit_sphere hn (isAlgebraic_of_mem_centers ha) hy hya
  exact hp d hd hdp

/-- A compact set supporting an infinite restricted orbit contains seeds outside any countable
set whose full orbits are infinite and disjoint from both boundary circles. -/
theorem exists_boundary_free_of_infinite_restrictedOrbit {n : ℕ} {r : ℝ} {K S : Set ℂ}
    (hn : n ≠ 0) (hK : IsCompact K) (h : ∃ p : ℂ, (restrictedOrbit n r K p).Infinite)
    (hS : S.Countable) :
    ∃ p ∈ K, p ∉ S ∧ Disjoint (orbit n n r r p) (diskBoundary r) ∧ (orbit n n r r p).Infinite := by
  obtain ⟨L, hL, hne, hLK, hinf, hmin⟩ := exists_minimal_compact_restrictedOrbit_subset hn hK h
  obtain ⟨p, hp, hpS, hpA⟩ := exists_mem_avoiding_circles hL hne hinf hmin hS
  exact ⟨p, hLK hp, hpS, disjoint_diskBoundary_of_avoiding_circles hn hpA,
    (hinf p hp).mono (restrictedOrbit_subset_orbit n r L p)⟩

/-- An infinite group has uncountably many seeds whose full orbit is infinite and disjoint
from both boundary circles. -/
theorem uncountable_infinite_orbit_disjoint_diskBoundary {n : ℕ} {r : ℝ}
    (h : Infinite (GG n n r r)) :
    ¬ {p : ℂ | (orbit n n r r p).Infinite ∧
      Disjoint (orbit n n r r p) (diskBoundary r)}.Countable := by
  intro hS
  have hn : n ≠ 0 := order_ne_zero_of_nonempty ⟨r, h⟩
  obtain ⟨K, hK, hKne, _, hinf, hmin⟩ := exists_minimal_compact_restrictedOrbit h
  obtain ⟨p, hp, hpS, hpA⟩ := exists_mem_avoiding_circles hK hKne hinf hmin hS
  exact hpS ⟨(hinf p hp).mono (restrictedOrbit_subset_orbit n r K p),
    disjoint_diskBoundary_of_avoiding_circles hn hpA⟩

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

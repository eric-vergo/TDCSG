/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalAvoidance
public import TDCSG.CriticalRadius.MinimalInteriorWords

/-!
# Large orbits at smaller radii

Orbit sizes tend uniformly to infinity on a compact set of seeds with infinite strict orbits.
For a minimal strict set invariant under full moves, a bounded search for such a target
with nonempty interior detects exactly the sufficiently large orbits in the set. The same
search length and size threshold work for all sufficiently close radii from below and for
every target between a fixed open set and the compact set.
-/

@[expose] public section

open Complex Filter Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n j M : ℕ} {r s : ℝ} {K U V T : Set ℂ} {p : ℂ}

/-- An infinite strict orbit provides a smaller radius at which nearby seeds all have
orbits larger than a prescribed bound. -/
theorem exists_lt_eventually_lt_encard_orbit_of_infinite_strictOrbit
    (hp : (strictOrbit n r p).Infinite) (M : ℕ) :
    ∃ t < r, ∀ᶠ x in 𝓝 p, ↑M < (orbit n n t t x).encard := by
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_iff_exists_infinite_strictOrbit.2 ⟨p, hp⟩⟩
  obtain ⟨F, hF, hfin, hcard⟩ := hp.exists_subset_ncard_eq (M + 1)
  obtain ⟨W, hW, hdis⟩ := hfin.t2_separation
  have hnear : ∀ᶠ t in 𝓝 r, ∀ y ∈ F, ∀ᶠ x in 𝓝 p, ∃ z ∈ orbit n n t t x, z ∈ W y := by
    refine hfin.eventually_all.2 fun y hy ↦ ?_
    obtain ⟨a, ha, hya⟩ := hF hy
    obtain ⟨k, hk⟩ := exists_mem_orbitWordBall hn hya
    filter_upwards [eventually_gt_nhds ha] with t ht
    have hhit : p ∈ strictWordHits n t k (W y) := ⟨a, ht, y, hk, (hW y).1⟩
    filter_upwards [(isOpen_strictWordHits n t k (hW y).2).mem_nhds hhit] with x hx
    obtain ⟨b, hb, z, hz, hzW⟩ := hx
    exact ⟨z, orbit_mono n n hb.le hb.le x (orbitWordBall_subset_orbit n b k x hz), hzW⟩
  have hlt : ∀ᶠ t in 𝓝[<] r, t < r := self_mem_nhdsWithin
  obtain ⟨t, ht, htW⟩ := (hlt.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ?_⟩
  filter_upwards [hfin.eventually_all.2 htW] with x hx
  choose! f hf hfW using hx
  have hinj : InjOn f F := fun y hy z hz he ↦ hdis.elim hy hz
    (not_disjoint_iff.2 ⟨f y, hfW y hy, he.symm ▸ hfW z hz⟩)
  have hM : ↑M < F.encard := by
    rw [← hfin.cast_ncard_eq, hcard, ENat.natCast_lt_natCast]
    exact Nat.lt_succ_self M
  exact hM.trans_le (encard_le_encard_of_injOn (fun y hy ↦ hf y hy) hinj)

/-- On a compact set of seeds with infinite strict orbits, the full orbit sizes exceed any
prescribed bound uniformly at all sufficiently large radii below the given one. -/
theorem exists_uniform_lt_encard_orbit (hT : IsCompact T)
    (hinf : ∀ y ∈ T, (strictOrbit n r y).Infinite) (M : ℕ) :
    ∃ t < r, ∀ s ≥ t, ∀ y ∈ T, ↑M < (orbit n n s s y).encard := by
  let A (t : Iio r) := interior {y : ℂ | ↑M < (orbit n n t t y).encard}
  have hmono : Monotone A := by
    intro a b hab
    exact interior_mono fun y hy ↦ hy.trans_le (encard_le_encard (orbit_mono n n hab hab y))
  have hsub : T ⊆ ⋃ t, A t := by
    intro p hp
    obtain ⟨t, ht, hnear⟩ :=
      exists_lt_eventually_lt_encard_orbit_of_infinite_strictOrbit (hinf p hp) M
    exact mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 hnear⟩
  obtain ⟨t, ht⟩ := hT.elim_directed_cover A (fun _ ↦ isOpen_interior) hsub hmono.directed_le
  refine ⟨t, t.2, fun s hs y hy ↦ ?_⟩
  have h : ↑M < (orbit n n t t y).encard := interior_subset (ht hy)
  exact h.trans_le (encard_le_encard (orbit_mono n n hs hs y))

/-- The uniform lower bound also applies to every orbit reaching the compact target,
regardless of the length bound and of the chosen subset of the target. -/
theorem exists_uniform_lt_encard_orbit_of_mem_orbitWordHits (hT : IsCompact T)
    (hinf : ∀ y ∈ T, (strictOrbit n r y).Infinite) (M : ℕ) :
    ∃ t < r, ∀ s ≥ t, ∀ j : ℕ, ∀ V ⊆ T, ∀ x ∈ orbitWordHits n s j V,
      ↑M < (orbit n n s s x).encard := by
  obtain ⟨t, ht, h⟩ := exists_uniform_lt_encard_orbit hT hinf M
  refine ⟨t, ht, ?_⟩
  rintro s hs j V hV x ⟨y, hy, hyV⟩
  rw [← orbit_eq_of_mem (orbitWordBall_subset_orbit n s j x hy)]
  exact h s hs y (hV hyV)

/-- In a minimal strict set invariant under full moves, bounded reachability of a target
between an open patch and a compact set of seeds with infinite strict orbit detects exactly
the large orbits, uniformly at nearby smaller radii. -/
theorem IsMinimalStrictSet.exists_orbitWordHits_eq_large (hK : IsMinimalStrictSet n r K)
    (hSat : ∀ x ∈ K, orbit n n r r x ⊆ K) (hT : IsCompact T) (hTK : T ⊆ K)
    (hinf : ∀ y ∈ T, (strictOrbit n r y).Infinite) (hU : IsOpen U) (hne : U.Nonempty)
    (hUT : U ⊆ T) :
    ∃ j M : ℕ, ∃ t < r, ∀ s ∈ Icc t r, ∀ V : Set ℂ, U ⊆ V → V ⊆ T →
      orbitWordHits n s j V = {x ∈ K | ↑M < (orbit n n s s x).encard} := by
  have hmeet : (K ∩ U).Nonempty := ⟨_, hTK (hUT hne.choose_spec), hne.choose_spec⟩
  obtain ⟨j, M, a, ha, hhit⟩ := hK.exists_uniform_orbitWordBall_hit hU hmeet
  obtain ⟨b, hb, hlarge⟩ := exists_uniform_lt_encard_orbit_of_mem_orbitWordHits hT hinf M
  refine ⟨j, M, max a b, max_lt ha hb, fun s hs V hUV hVT ↦ ?_⟩
  obtain ⟨has, hbs⟩ := max_le_iff.1 hs.1
  have hsub (x : ℂ) (hx : x ∈ K) : orbit n n s s x ⊆ K :=
    (orbit_mono n n hs.2 hs.2 x).trans (hSat x hx)
  ext x
  constructor
  · intro hx
    refine ⟨?_, hlarge s hbs j V hVT x hx⟩
    obtain ⟨y, hy, hyV⟩ := hx
    have hxy : x ∈ orbit n n s s y :=
      (orbit_eq_of_mem (orbitWordBall_subset_orbit n s j x hy)).symm ▸ mem_orbit_self n n s s x
    exact hsub y (hTK (hVT hyV)) hxy
  · rintro ⟨hx, hcard⟩
    obtain ⟨y, hy, hyU⟩ := hhit s ⟨has, hs.2⟩ x (hsub x hx) hcard
    exact ⟨y, hy, hUV hyU⟩

/-- A bounded reachability set detecting the large orbits of a fully invariant set is
itself invariant under all moves at that radius. -/
theorem orbit_subset_orbitWordHits_of_eq_large (hSat : ∀ x ∈ K, orbit n n r r x ⊆ K)
    (hs : s ≤ r) (he : orbitWordHits n s j V = {x ∈ K | ↑M < (orbit n n s s x).encard})
    {x : ℂ} (hx : x ∈ orbitWordHits n s j V) : orbit n n s s x ⊆ orbitWordHits n s j V := by
  rw [he] at hx ⊢
  intro y hy
  refine ⟨hSat x hx.1 (orbit_mono n n hs hs x hy), ?_⟩
  rw [orbit_eq_of_mem hy]
  exact hx.2

end TDCSG.CriticalRadius

end

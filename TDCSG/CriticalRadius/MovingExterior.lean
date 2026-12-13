/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalInteriorIsolation

/-!
# Exterior orbit bounds for nearby radii

A compact set of seeds with finite restricted orbits in a fixed closed set has a uniform
orbit size bound on a neighborhood, for all sufficiently close radii.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K L : Set ℂ} {p : ℂ}

private theorem restrictedOrbit_subset_of_le_radius {s : ℝ} (hrs : r ≤ s) :
    restrictedOrbit n r L p ⊆ restrictedOrbit n s L p := by
  intro x hx
  change RestrictedReach n r L p x at hx
  induction hx with
  | self hp => exact RestrictedReach.self hp
  | step _ hc hxc hxL ih =>
    exact RestrictedReach.step ih hc (closedBall_subset_closedBall hrs hxc) hxL

private theorem exists_lt_finite_restrictedOrbit (hp : (restrictedOrbit n r L p).Finite) :
    ∃ s > r, (restrictedOrbit n s L p).Finite := by
  let C : Set ℂ := {leftCenter, rightCenter}
  have hC : C.Finite := (finite_singleton rightCenter).insert leftCenter
  have hguard : ∀ᶠ s in 𝓝 r, ∀ x ∈ restrictedOrbit n r L p, ∀ c ∈ C,
      dist x c ≤ s → dist x c ≤ r := by
    refine hp.eventually_all.2 fun x _ ↦ hC.eventually_all.2 fun c _ ↦ ?_
    by_cases h : dist x c ≤ r
    · exact Eventually.of_forall fun _ _ ↦ h
    · exact (eventually_lt_nhds (lt_of_not_ge h)).mono fun _ hs hxs ↦ (hs.not_ge hxs).elim
  have hnear : ∀ᶠ s in 𝓝[>] r, r < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hstep⟩ := (hnear.and (hguard.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s, hs, hp.subset ?_⟩
  intro x hx
  change RestrictedReach n s L p x at hx
  induction hx with
  | self hp => exact RestrictedReach.self hp
  | @step x c _ hc hxc hxL ih =>
    exact RestrictedReach.step ih hc (hstep x ih c hc hxc) hxL

/-- Nearby radii and seeds near a compact family of finite restricted orbits have a common
bound on the sizes of their orbits in the same closed restriction. -/
theorem exists_open_eventually_encard_restrictedOrbit_le
    (hn : n ≠ 0) (hK : IsCompact K) (hL : IsClosed L)
    (hfin : ∀ p ∈ K, (restrictedOrbit n r L p).Finite) :
    ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ ∃ M : ℕ,
      ∀ᶠ s in 𝓝 r, ∀ p ∈ W, (restrictedOrbit n s L p).encard ≤ M := by
  have hstable : ∀ᶠ s in 𝓝 r, ∀ q ∈ K, (restrictedOrbit n s L q).Finite := by
    refine hK.eventually_forall_of_forall_eventually ?_
    intro q hq
    obtain ⟨t, ht, htfin⟩ := exists_lt_finite_restrictedOrbit (hfin q hq)
    obtain ⟨M, hM⟩ := exists_eventually_encard_restrictedOrbit_le_of_finite hn hL htfin
    have hfst : Tendsto Prod.fst (𝓝 (r, q)) (𝓝 r) := continuous_fst.continuousAt
    have hsnd : Tendsto Prod.snd (𝓝 (r, q)) (𝓝 q) := continuous_snd.continuousAt
    filter_upwards [hfst.eventually (eventually_lt_nhds ht), hsnd.eventually hM] with z hz hbound
    exact (finite_of_encard_le_coe hbound).subset (restrictedOrbit_subset_of_le_radius hz.le)
  have hnear : ∀ᶠ s in 𝓝[>] r, r < s := self_mem_nhdsWithin
  obtain ⟨t, ht, htfin⟩ := (hnear.and (hstable.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨W, hW, hKW, M, hM⟩ := exists_open_encard_restrictedOrbit_le hn hK hL htfin
  exact ⟨W, hW, hKW, M, (eventually_lt_nhds ht).mono fun _ hs q hq ↦
    (encard_le_encard (restrictedOrbit_subset_of_le_radius hs.le)).trans (hM q hq)⟩

/-- Near a minimal strict set with nonempty interior at a transcendental radius, full orbits
that avoid its interior have uniformly bounded sizes for all sufficiently close radii. -/
theorem IsMinimalStrictSet.exists_open_eventually_encard_orbit_le_of_disjoint_interior
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty) (hr : ¬ IsAlgebraic ℚ r) :
    ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ ∃ M : ℕ,
      ∀ᶠ s in 𝓝 r, ∀ p ∈ W, Disjoint (orbit n n s s p) (interior K) →
        (orbit n n s s p).encard ≤ M := by
  let L := (interior K)ᶜ
  have hfin (p : ℂ) (hp : p ∈ K) : (restrictedOrbit n r L p).Finite := by
    refine (finite_orbit_inter_finite_strictOrbit hK.order_ne_zero (hK.infinite p hp)).subset ?_
    intro x hx
    have hxO := restrictedOrbit_subset_orbit n r L p hx
    refine ⟨hxO, hK.finite_strictOrbit_of_mem_frontier hInt ?_⟩
    rw [hK.compact.isClosed.frontier_eq]
    exact ⟨hK.orbit_subset hInt hr hp hxO, RestrictedReach.mem hx⟩
  obtain ⟨W, hW, hKW, M, hM⟩ := exists_open_eventually_encard_restrictedOrbit_le
    hK.order_ne_zero hK.compact isOpen_interior.isClosed_compl hfin
  refine ⟨W, hW, hKW, M, hM.mono fun s hs p hp hdis ↦ ?_⟩
  have hsub : orbit n n s s p ⊆ L := fun _ hx ↦ disjoint_left.1 hdis hx
  rw [← restrictedOrbit_eq_orbit_of_subset hK.order_ne_zero hsub]
  exact hs p hp

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MovingSaturation
import TDCSG.CriticalRadius.MovingExterior

/-!
# Large orbits in a fixed neighborhood of a moving disk set

A minimal strict set with interior at a transcendental radius has a fixed open neighborhood
where one finite disk formula detects large orbits at all nearby radii. At nearby larger
radii these are exactly the infinite orbits in the neighborhood.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K : Set ℂ}

/-- A compact moving disk set with algebraic centers varies continuously in Hausdorff
distance at a transcendental radius. -/
theorem tendsto_hausdorffDist_movingDiskSet {T : Finset (Finset ℂ)}
    (hr : ¬ IsAlgebraic ℚ r) (hT : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a)
    (hc : IsCompact (movingDiskSet T r)) :
    Tendsto (fun s ↦ hausdorffDist (movingDiskSet T s) (movingDiskSet T r)) (𝓝 r) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hreg := (eventually_closure_interior_movingDiskSet_eq hr hT).self_of_nhds
  have hint := (eventually_interior_movingDiskSet_eq hr hT).self_of_nhds
  have hnear : ∀ᶠ s in 𝓝 r, ∀ x ∈ movingDiskSet T r, ∃ y ∈ movingDiskSet T s, dist x y < ε / 2 := by
    refine hc.eventually_forall_of_forall_eventually ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hreg.symm.subset hx) _ (half_pos hε)
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hint.subset hy)
    have hfst : Tendsto Prod.fst (𝓝 (r, x)) (𝓝 r) := continuous_fst.continuousAt
    have hsnd : Tendsto Prod.snd (𝓝 (r, x)) (𝓝 x) := continuous_snd.continuousAt
    filter_upwards [hfst.eventually (eventually_gt_nhds ht),
      (hsnd.dist tendsto_const_nhds).eventually_lt_const hxy] with z hz hzy
    exact ⟨y, movingDiskSet_mono T hz.le hyt, hzy⟩
  let W := ⋃ p ∈ movingDiskSet T r, ball p (ε / 2)
  have hW : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hsub : movingDiskSet T r ⊆ W :=
    fun p hp ↦ mem_iUnion₂.2 ⟨p, hp, mem_ball_self (half_pos hε)⟩
  filter_upwards [hnear, eventually_movingDiskSet_subset_open hW hsub] with s hs hsW
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hsW hx)
    exact ⟨p, hp, (mem_ball.1 hxp).le⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hs x hx
    exact ⟨y, hy, hxy.le⟩

/-- A single orbit size threshold describes the moving disks on a fixed open neighborhood
of the original set, for radii on both sides. At and above the original radius, the moving
set is minimal for strict moves and consists of dense infinite full orbits. -/
theorem IsMinimalStrictSet.exists_movingDiskSet_neighborhood
    (hK : IsMinimalStrictSet n r K) (hInt : (interior K).Nonempty) (hr : ¬ IsAlgebraic ℚ r) :
    ∃ T : Finset (Finset ℂ), (∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) ∧ movingDiskSet T r = K ∧
      ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ ∃ M : ℕ, ∀ᶠ s in 𝓝 r, let D := movingDiskSet T s
        D ⊆ W ∧ D = {x ∈ W | ↑M < (orbit n n s s x).encard} ∧
        (∀ x ∈ D, orbit n n s s x ⊆ D) ∧
        (r ≤ s → D = {x ∈ W | (orbit n n s s x).Infinite} ∧ IsMinimalStrictSet n s D ∧
          ∀ x ∈ D, closure (orbit n n s s x) = D) := by
  obtain ⟨T, hT, he, -, ⟨L, t, ht, hL⟩, hgrow, -⟩ := hK.exists_moving_disk_family hInt hr
  change movingDiskSet T r = K at he
  obtain ⟨W, hW, hKW, N, hN⟩ :=
    hK.exists_open_eventually_encard_orbit_le_of_disjoint_interior hInt hr
  let M := max L N
  obtain ⟨u, hu, hM⟩ := hgrow M
  have hMW := eventually_movingDiskSet_subset_open hW (he.subset.trans hKW)
  have hsat := eventually_orbit_subset_movingDiskSet hK.order_ne_zero hr hT
    (by rw [he]; exact fun _ ↦ hK.orbit_subset hInt hr)
  have hge := eventually_nhdsWithin_iff.1 (hK.eventually_movingDiskSet_of_ge hInt hr hT he)
  refine ⟨T, hT, he, W, hW, hKW, M, ?_⟩
  filter_upwards [hMW, hsat, hN, hge, eventually_gt_nhds ht, eventually_gt_nhds hu]
    with s hsW hsSat hsN hsge hts hus
  have hlarge {x : ℂ} (hx : (orbit n n s s x).Infinite) :
      ↑M < (orbit n n s s x).encard := by
    rw [hx.encard_eq]
    exact ENat.natCast_lt_top _
  have hmem {x : ℂ} (hx : x ∈ W) (hcard : ↑M < (orbit n n s s x).encard) :
      x ∈ movingDiskSet T s := by
    have hhit : ¬ Disjoint (orbit n n s s x) (interior K) :=
      fun h ↦ hcard.not_ge ((hsN x hx h).trans (ENat.natCast_le_natCast.2 (le_max_right L N)))
    obtain ⟨y, hyx, hy⟩ := not_disjoint_iff.1 hhit
    have hyD : y ∈ movingDiskSet T s := by
      rcases le_total r s with hrs | hsr
      · exact movingDiskSet_mono T hrs (he.symm.subset (interior_subset hy))
      · refine (hL s ⟨hts.le, hsr⟩).1.symm.subset ⟨interior_subset hy, ?_⟩
        rw [orbit_eq_of_mem hyx]
        exact (ENat.natCast_le_natCast.2 (le_max_left L N)).trans_lt hcard
    exact hsSat y hyD ((orbit_eq_of_mem hyx).symm ▸ mem_orbit_self n n s s x)
  refine ⟨hsW, Subset.antisymm ?_ (fun _ hx ↦ hmem hx.1 hx.2), hsSat, ?_⟩
  · intro x hx
    refine ⟨hsW hx, ?_⟩
    rcases le_total r s with hrs | hsr
    · exact hlarge ((hsge hrs).1.infinite x hx)
    · exact hM s ⟨hus.le, hsr⟩ x hx
  · intro hrs
    obtain ⟨hD, -, hdense, -⟩ := hsge hrs
    refine ⟨Subset.antisymm ?_ ?_, hD, fun x hx ↦ (hdense x hx).2⟩
    · exact fun x hx ↦ ⟨hsW hx, hD.infinite x hx⟩
    · exact fun _ hx ↦ hmem hx.1 (hlarge hx.2)

end TDCSG.CriticalRadius

end

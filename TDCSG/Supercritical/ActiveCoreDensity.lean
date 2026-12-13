/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.ActiveCore
import TDCSG.Supercritical.LargeOverlap
import TDCSG.Supercritical.LargeOverlapGeometry
import TDCSG.Supercritical.QuadraticEntry
import TDCSG.Supercritical.QuadraticOverlap
import TDCSG.Supercritical.OtherOrders
import TDCSG.Supercritical.Domains
import TDCSG.CriticalRadius.BoundaryFreeOrbit
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Orbit closures on the active core

A dense set of overlap targets admits paths that reverse on orbit closures.
Local density on any common reachable region then determines the whole closure.
-/

public section

open Metric Set TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {p : ℂ}

/-- Every target in the density argument can be approximated by points whose
orbits miss both rims. The equal-order supergroup suffices for circle avoidance. -/
private theorem dense_avoiding_boundary (hm : m ≠ 0) (hn : n ≠ 0) (r : ℝ) :
    Dense {z | Disjoint (orbit m n r r z) (diskBoundary r)} := by
  let A := {a : ℂ | IsAlgebraic ℚ a}
  let : Countable A := (Algebraic.countable ℚ ℂ).to_subtype
  have hd (a : A) : Dense (sphere (a : ℂ) r)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (interior_sphere' _ _)
  refine (dense_iInter_of_isOpen (fun _ ↦ isClosed_sphere.isOpen_compl) hd).mono ?_
  intro z hz
  have hL := Nat.lcm_ne_zero hm hn
  have hsub : orbit m n r r z ⊆ orbit (m.lcm n) (m.lcm n) r r z := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, GG_le_of_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) hL hL _ _ hg, rfl⟩
  exact (disjoint_diskBoundary_of_avoiding_circles hL
    (fun a ha ↦ mem_iInter.mp hz ⟨a, ha⟩)).mono_left hsub

private theorem smaller_orbit_of_disjoint (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : Disjoint (orbit m n r r p) (diskBoundary r)) :
    orbit m n r r p ⊆ {z | ∃ t < r, z ∈ orbit m n t t p} := by
  let S := {z | ∃ t < r, z ∈ orbit m n t t p}
  have hmap {k : ℕ} {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hg : ∀ t, diskPerm k c t ∈ GG m n t t) :
      MapsTo (diskPerm k c r) S S := by
    rintro x ⟨t, ht, hx⟩
    rw [diskPerm_apply]
    by_cases hxc : x ∈ closedBall c r
    · have hne : dist x c ≠ r := fun h ↦ disjoint_left.mp hd
        (orbit_mono m n ht.le ht.le p hx) (mem_diskBoundary_iff.mpr ⟨c, hc, mem_sphere.mpr h⟩)
      have hlt := (mem_closedBall.mp hxc).lt_of_ne hne
      let s := max t (dist x c)
      have hts : t ≤ s := le_max_left _ _
      have hs : x ∈ closedBall c s := mem_closedBall.mpr (le_max_right _ _)
      refine ⟨s, max_lt ht hlt, ?_⟩
      rw [diskRotation_of_mem hxc, ← diskRotation_of_mem hs]
      exact apply_mem_orbit (hg s) (orbit_mono m n hts hts p hx)
    · rw [diskRotation_of_notMem hxc]
      exact ⟨t, ht, hx⟩
  exact orbit_subset (show p ∈ S from ⟨r - 1, by linarith, mem_orbit_self _ _ _ _ _⟩)
    (mem_preserving_of_mapsTo hm (iterate_genA_self hm r)
      (hmap (by simp) (fun t ↦ permA_mem_GG m n t t)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r)
      (hmap (by simp) (fun t ↦ permB_mem_GG m n t t)))

private theorem core_subset_of_open_overlap (hm : m ≠ 0) (hn : n ≠ 0) (hr : 1 < r)
    (h : ball leftCenter r ∩ ball rightCenter r ⊆ closure (orbit m n r r p)) :
    activeCore m n r ⊆ closure (orbit m n r r p) := by
  have hpow {c : ℂ} {k : ℕ} (hg : ∀ t, diskPerm k c t ∈ GG m n t t)
      (hc : ball leftCenter r ∩ ball rightCenter r ⊆ ball c r)
      {z y : ℂ} (hz : z ∈ overlap r) (hy : y ∈ rotOrbit k c z) :
      y ∈ closure (orbit m n r r p) := by
    obtain ⟨i, rfl⟩ := hy
    have hcont : Continuous (rotation k c) := (rotationIsometry k c).continuous
    have hsub : overlap r ⊆ (rotation k c)^[i] ⁻¹' closure (orbit m n r r p) := by
      rw [← closure_open_overlap hr]
      refine closure_minimal ?_ (isClosed_closure.preimage (hcont.iterate i))
      intro x hx
      let t := dist x c
      have hxc : x ∈ closedBall c t := mem_closedBall.mpr le_rfl
      have hmap : MapsTo (diskRotation k c t) (orbit m n t t x) (orbit m n t t x) :=
        fun _ hy ↦ apply_mem_orbit (hg t) hy
      rw [mem_preimage, ← iterate_diskRotation_of_mem hxc]
      exact orbit_subset_closure_of_lt hm hn (mem_ball.mp (hc hx)) (h hx)
        (hmap.iterate i (mem_orbit_self _ _ _ _ _))
    exact hsub hz
  rintro y ⟨z, hz, hy | hy⟩
  · exact hpow (fun t ↦ permA_mem_GG m n t t) inter_subset_left hz hy
  · exact hpow (fun t ↦ permB_mem_GG m n t t) inter_subset_right hz hy

/-- If every overlap seed can reach a region and each seed there approximates the
whole region, the active core is the common orbit closure of all its points. -/
theorem closure_orbit_eq_activeCore_of_reaching_region (hm : m ≠ 0) (hn : n ≠ 0)
    (hr : 1 < r) {K : Set ℂ}
    (hreach : ∀ z ∈ overlap r, ∃ x ∈ orbit m n r r z, x ∈ K)
    (hdense : ∀ x ∈ K, K ⊆ closure (orbit m n r r x)) (hp : p ∈ activeCore m n r) :
    closure (orbit m n r r p) = activeCore m n r := by
  refine Subset.antisymm (closure_minimal (orbit_subset_activeCore hp)
    (isCompact_activeCore _ _ _).isClosed) ?_
  obtain ⟨z, hz, hz'⟩ := mem_activeCore_iff.mp hp
  obtain ⟨x, hx, hx'⟩ := hreach z hz'
  rw [← orbit_eq_of_mem hz, ← orbit_eq_of_mem hx]
  apply core_subset_of_open_overlap hm hn hr
  intro y hy
  by_contra hmiss
  obtain ⟨q, ⟨hq, hq'⟩, hd⟩ := (dense_avoiding_boundary hm hn r).inter_open_nonempty _
    ((isOpen_ball.inter isOpen_ball).inter isClosed_closure.isOpen_compl) ⟨y, hy, hmiss⟩
  obtain ⟨w, hw, hw'⟩ := hreach q ⟨ball_subset_closedBall hq.1, ball_subset_closedBall hq.2⟩
  obtain ⟨t, ht, hwt⟩ := smaller_orbit_of_disjoint hm hn hd hw
  have hsub := orbit_subset_closure_of_lt hm hn ht (hdense x hx' hw')
  rw [orbit_eq_of_mem hwt] at hsub
  exact hq' (hsub (mem_orbit_self _ _ _ _ _))

/-- The linear margin gives the same orbit closure at every active seed. -/
theorem closure_orbit_eq_activeCore_of_large_orders (hm : 110 ≤ m) (hn : 110 ≤ n)
    (hr : 1 + 110 / (min m n : ℕ) ≤ r) (hr' : r ≤ 2) (hp : p ∈ activeCore m n r) :
    closure (orbit m n r r p) = activeCore m n r := by
  have hk : 0 < min m n := by omega
  have hr₁ : 1 < r := by linarith [show (0 : ℝ) < 110 / (min m n : ℕ) by positivity]
  have he : 1 + 7 / (min m n : ℕ) ≤ r := le_trans (by gcongr; norm_num) hr
  have hf {x : ℂ} (hx : ‖x‖ < 10 / (min m n : ℕ)) : ‖x‖ + 1 + 100 / (min m n : ℕ) < r := by
    linarith [show 10 / (min m n : ℕ) + 100 / (min m n : ℕ) = (110 : ℝ) / (min m n : ℕ) by ring]
  apply closure_orbit_eq_activeCore_of_reaching_region (by omega) (by omega) hr₁
    (K := {x : ℂ | ‖x‖ < 10 / (min m n : ℕ)}) _ _ hp
  · exact fun _ hz ↦ orbit_meets_central_ball (by omega) (by omega) he hr' hz
  · exact fun _ hx _ hy ↦ mem_closure_orbit_of_large_orders (by omega) (by omega) (hf hx) (hf hy)

/-- The quadratic margin suffices at equality and for seeds on either rim. -/
theorem closure_orbit_eq_activeCore_of_quadratic_margin (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hr : 1 < r) (hr' : r ≤ 2) (h : 40000 / (min m n : ℕ) ^ 2 ≤ r ^ 2 - 1)
    (hp : p ∈ activeCore m n r) : closure (orbit m n r r p) = activeCore m n r := by
  apply closure_orbit_eq_activeCore_of_reaching_region (by omega) (by omega) hr
    (K := {x : ℂ | |x.re| ≤ (r ^ 2 - 1) / 8 ∧ |x.im| ≤ √(r ^ 2 - 1) / 8}) _ _ hp
  · exact fun _ hz ↦ orbit_meets_quadratic_box hm hn hr hr' h hz
  · exact fun _ hx _ hy ↦ mem_closure_orbit_of_quadratic_margin hm hn hr hr' h
      hx.1 hx.2 hy.1 hy.2

/-- Whenever every overlap seed has infinite orbit, membership in the active core
is an exact test for infinitude throughout the plane. -/
theorem infinite_orbit_iff_mem_activeCore (h : AllInfinite m n r (overlap r)) :
    (orbit m n r r p).Infinite ↔ p ∈ activeCore m n r := by
  constructor
  · intro hi
    by_contra hp
    exact hi (finite_orbit_of_notMem_activeCore hp)
  · intro hp
    obtain ⟨z, hz, hz'⟩ := mem_activeCore_iff.mp hp
    rw [← orbit_eq_of_mem hz]
    exact h.2 z hz'

/-- Above either sufficient bound, the active core is exactly the set of infinite-orbit
seeds and exactly the set of seeds whose orbit closure is that core. -/
theorem activeCore_classification (hm : 110 ≤ m) (hn : 110 ≤ n)
    (hr : min (1 + 110 / (min m n : ℕ) : ℝ) (√(1 + 40000 / (min m n : ℕ) ^ 2)) ≤ r)
    (p : ℂ) : ((orbit m n r r p).Infinite ↔ p ∈ activeCore m n r) ∧
      (closure (orbit m n r r p) = activeCore m n r ↔ p ∈ activeCore m n r) := by
  have h := min_le_iff.mp hr
  have hi : AllInfinite m n r (overlap r) :=
    h.elim (allInfinite_overlap_of_large_orders hm hn) (allInfinite_overlap_of_sqrt_le hm hn)
  refine ⟨infinite_orbit_iff_mem_activeCore hi, ?_, ?_⟩
  · intro he
    rw [← he]
    exact subset_closure (mem_orbit_self _ _ _ _ _)
  intro hp
  rcases le_total r 2 with hr' | hr'
  · rcases h with h | h
    · exact closure_orbit_eq_activeCore_of_large_orders hm hn h hr' hp
    · obtain ⟨hr₀, he⟩ := Real.sqrt_le_iff.mp h
      have hk : 0 < min m n := by omega
      have hpos : (0 : ℝ) < 40000 / (min m n : ℕ) ^ 2 := by positivity
      exact closure_orbit_eq_activeCore_of_quadratic_margin (by omega) (by omega)
        (by nlinarith) hr' (by linarith) hp
  · rw [activeCore_eq_closedUnion (by omega) (by omega) hr'] at hp ⊢
    have hd := (density_iff_of_large_orders hm hn (by linarith) _ (.inl rfl)).2.mpr hr'
    exact (denseOrbit_iff_closure_eq hp).mp (hd.2 p hp)

end TDCSG.Supercritical

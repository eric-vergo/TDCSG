/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Topology.Order.LocalExtr
public import TDCSG.CriticalRadius.ThresholdContacts
import Mathlib.Analysis.Convex.Topology
import TDCSG.Family.StrictInterior

/-!
# The threshold for an infinite orbit from a given seed

If some radius gives an infinite group, every seed has a least radius giving an
infinite orbit. This threshold is 1-Lipschitz in the seed, with minimum the critical
radius. At the threshold the closure of the strict orbit lies in one level set.
A finite strict orbit forces a boundary hit reachable by strict moves.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {p q : ℂ} {r : ℝ}

/-- The least radius at which the orbit of `p` is infinite, when such a radius exists. -/
noncomputable def seedThreshold (n : ℕ) (p : ℂ) : ℝ :=
  sInf {r : ℝ | (orbit n n r r p).Infinite}

/-- Increasing the radius by the distance between two seeds transports infinitude. -/
theorem infinite_orbit_add_dist (hp : (orbit n n r r p).Infinite) (q : ℂ) :
    (orbit n n (r + dist p q) (r + dist p q) q).Infinite := by
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hp⟩
  exact infinite_orbit_of_activeCenters_subset_closedBall hn hp
    ((activeCenters_subset_closedBall hn).trans (closedBall_subset_closedBall' le_rfl))

/-- If the group is infinite at some radius, every seed has an infinite orbit at some radius. -/
theorem exists_infinite_orbit_of_nonempty (hn : (infiniteRadii n).Nonempty) (p : ℂ) :
    ∃ r : ℝ, (orbit n n r r p).Infinite := by
  obtain ⟨q, hq⟩ := exists_infinite_orbit_criticalRadius hn
  exact ⟨_, infinite_orbit_add_dist hq p⟩

/-- The infinite-orbit radii of a seed form the closed half-line starting at its threshold. -/
theorem infinite_orbit_iff_seedThreshold_le (hn : (infiniteRadii n).Nonempty) :
    (orbit n n r r p).Infinite ↔ seedThreshold n p ≤ r := by
  obtain ⟨s, hs⟩ := exists_infinite_orbit_of_nonempty hn p
  obtain ⟨t, -, he⟩ := (infinite_orbit_radii n n p).resolve_left
    (Set.Nonempty.ne_empty ⟨s, hs⟩)
  change r ∈ {u : ℝ | (orbit n n u u p).Infinite} ↔ _
  rw [seedThreshold, he, csInf_Ici, mem_Ici]

/-- The orbit at a seed's own threshold is infinite. -/
theorem infinite_orbit_seedThreshold (hn : (infiniteRadii n).Nonempty) (p : ℂ) :
    (orbit n n (seedThreshold n p) (seedThreshold n p) p).Infinite :=
  (infinite_orbit_iff_seedThreshold_le hn).2 le_rfl

/-- Changing the seed changes the threshold by at most the distance moved. -/
theorem lipschitzWith_seedThreshold (hn : (infiniteRadii n).Nonempty) :
    LipschitzWith 1 (seedThreshold n) := by
  have h (x y : ℂ) : seedThreshold n y ≤ seedThreshold n x + dist x y :=
    (infinite_orbit_iff_seedThreshold_le hn).1
      (infinite_orbit_add_dist (infinite_orbit_seedThreshold hn x) y)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [dist_comm]
    exact sub_le_iff_le_add'.2 (h y x)
  · exact sub_le_iff_le_add'.2 (h x y)

/-- The critical radius is the attained minimum of the seed thresholds. -/
theorem isLeast_seedThreshold (hn : (infiniteRadii n).Nonempty) :
    IsLeast (range (seedThreshold n)) (criticalRadius n) := by
  have hle (x : ℂ) : criticalRadius n ≤ seedThreshold n x :=
    criticalRadius_le (infinite_GG_of_infinite_orbit (infinite_orbit_seedThreshold hn x))
  obtain ⟨x, hx⟩ := exists_infinite_orbit_criticalRadius hn
  exact ⟨⟨x, ((infinite_orbit_iff_seedThreshold_le hn).1 hx).antisymm (hle x)⟩,
    by rintro _ ⟨y, rfl⟩; exact hle y⟩

/-- A path feasible below a seed's threshold reaches another seed with the same threshold. -/
theorem seedThreshold_eq_of_mem_strictOrbit (hn : (infiniteRadii n).Nonempty)
    (hq : q ∈ strictOrbit n (seedThreshold n p) p) :
    seedThreshold n q = seedThreshold n p := by
  obtain ⟨s, hs, hq⟩ := hq
  have h (t : ℝ) (ht : s ≤ t) :
      seedThreshold n q ≤ t ↔ seedThreshold n p ≤ t := by
    rw [← infinite_orbit_iff_seedThreshold_le hn, ← infinite_orbit_iff_seedThreshold_le hn,
      orbit_eq_of_mem (orbit_mono n n ht ht p hq)]
  refine ((h _ hs.le).2 le_rfl).antisymm (le_of_not_gt fun hlt ↦ ?_)
  exact (max_lt hs hlt).not_ge ((h _ (le_max_left _ _)).1 (le_max_right _ _))

/-- At the threshold of a seed, the closure of its strict orbit has constant threshold. -/
theorem seedThreshold_eq_of_mem_closure_strictOrbit (hn : (infiniteRadii n).Nonempty)
    (hq : q ∈ closure (strictOrbit n (seedThreshold n p) p)) :
    seedThreshold n q = seedThreshold n p := by
  have he : EqOn (seedThreshold n) (fun _ ↦ seedThreshold n p)
      (strictOrbit n (seedThreshold n p) p) :=
    fun _ hx ↦ seedThreshold_eq_of_mem_strictOrbit hn hx
  exact he.closure (lipschitzWith_seedThreshold hn).continuous continuous_const hq

/-- If the strict orbit is finite but the full orbit is infinite, some strict path
reaches the boundary of a disk. -/
theorem nonempty_strictOrbit_inter_diskBoundary_of_finite
    (hp : (orbit n n r r p).Infinite) (hfin : (strictOrbit n r p).Finite) :
    (strictOrbit n r p ∩ diskBoundary r).Nonempty := by
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hp⟩
  have hhit : ¬ Disjoint (orbit n n r r p) (diskBoundary r) := by
    intro hd
    rw [strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hd] at hfin
    exact hp hfin
  obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 hhit
  have hp' : p ∈ orbit n n r r b := (orbit_eq_of_mem hb).symm.subset (mem_orbit_self _ _ _ _ _)
  rw [orbit_eq_iUnion_strictOrbit hn hb'] at hp'
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 hp'
  exact ⟨y, mem_strictOrbit_comm.1 hpy, hy.2⟩

/-- The first boundary hit pulls back to a test centered at an algebraic integer
of the rotation field. -/
theorem exists_frameTestCenter_of_finite_strictOrbit
    (hp : (orbit n n r r p).Infinite) (hfin : (strictOrbit n r p).Finite) :
    ∃ a ∈ frameTestCenters n r p, a ∈ cyclotomicField n ∧ IsIntegral ℤ a ∧ r = dist p a := by
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨y, ⟨s, hs, hy⟩, hby⟩ := nonempty_strictOrbit_inter_diskBoundary_of_finite hp hfin
  obtain ⟨c, hc, hyc⟩ := mem_diskBoundary_iff.1 hby
  rw [← image_reachableFrames_eq_orbit hn] at hy
  obtain ⟨⟨u, b⟩, hf, rfl⟩ := hy
  have ha : (c - b) / u ∈ frameTestCenters n r p :=
    ⟨u, b, c, ReachableFrame.mono hf hs.le, hc, sphere_subset_closedBall hyc, rfl⟩
  refine ⟨_, ha, mem_cyclotomicField_of_mem_frameTestCenters ha,
    isIntegral_of_mem_frameTestCenters hn ha, ?_⟩
  rw [← dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one
    (ReachableFrame.pow_fst_eq_one hf hn) hn)]
  exact (mem_sphere.1 hyc).symm

/-- An algebraic seed with finite strict orbit at its threshold has algebraic threshold. -/
theorem isAlgebraic_seedThreshold_of_finite_strictOrbit (hn : (infiniteRadii n).Nonempty)
    (hp : IsAlgebraic ℚ p) (hfin : (strictOrbit n (seedThreshold n p) p).Finite) :
    IsAlgebraic ℚ (seedThreshold n p) := by
  obtain ⟨a, -, ha, -, he⟩ := exists_frameTestCenter_of_finite_strictOrbit
    (infinite_orbit_seedThreshold hn p) hfin
  rw [he]
  exact isAlgebraic_dist hp (isAlgebraic_of_mem_cyclotomicField ha)

/-- A local maximum of the threshold with finite strict orbit is finitely isolated. -/
theorem finitelyIsolated_of_isLocalMax_seedThreshold_of_finite_strictOrbit
    (hn : (infiniteRadii n).Nonempty) (hmax : IsLocalMax (seedThreshold n) p)
    (hfin : (strictOrbit n (seedThreshold n p) p).Finite) :
    Family.FinitelyIsolated n (seedThreshold n p) p := by
  apply Family.finitelyIsolated_of_mem_interior_infinite_orbit (order_ne_zero_of_nonempty hn) hfin
  simp only [infinite_orbit_iff_seedThreshold_le hn, mem_interior_iff_mem_nhds]
  exact hmax

/-- A local maximum of the threshold with finite strict orbit has algebraic value. -/
theorem isAlgebraic_seedThreshold_of_isLocalMax_of_finite_strictOrbit
    (hn : (infiniteRadii n).Nonempty) (hmax : IsLocalMax (seedThreshold n) p)
    (hfin : (strictOrbit n (seedThreshold n p) p).Finite) :
    IsAlgebraic ℚ (seedThreshold n p) :=
  Family.isAlgebraic_of_mem_infiniteIsolationRadii
    ⟨p, finitelyIsolated_of_isLocalMax_seedThreshold_of_finite_strictOrbit hn hmax hfin,
      infinite_orbit_seedThreshold hn p⟩

/-- At a local minimum the seed gives a minimum enclosing disk for all its active centers.
Any improvement elsewhere would improve the radius along a segment starting at the seed. -/
theorem isLeast_enclosing_radius_of_isLocalMin_seedThreshold (hn : (infiniteRadii n).Nonempty)
    (hmin : IsLocalMin (seedThreshold n) p) :
    IsLeast {s : ℝ | ∃ q : ℂ, activeCenters n (seedThreshold n p) p ⊆ closedBall q s}
      (seedThreshold n p) := by
  have hn' := order_ne_zero_of_nonempty hn
  have hp : activeCenters n (seedThreshold n p) p ⊆ closedBall p (seedThreshold n p) :=
    activeCenters_subset_closedBall hn'
  refine ⟨⟨p, hp⟩, ?_⟩
  rintro s ⟨q, hq⟩
  have hnear : {x | seedThreshold n p ≤ seedThreshold n x} ∈ 𝓝 p := hmin
  have hseg := segment_subset_closure_openSegment (left_mem_segment ℝ p q)
  obtain ⟨_, hx, a, b, ha, hb, hab, rfl⟩ := mem_closure_iff_nhds.1 hseg _ hnear
  have hsub : activeCenters n (seedThreshold n p) p ⊆
      closedBall (a • p + b • q) (a * seedThreshold n p + b * s) := by
    intro z hz
    refine mem_closedBall'.2 (((convexOn_univ_dist z).2 (mem_univ p) (mem_univ q)
      ha.le hb.le hab).trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall'.1 (hp hz)) ha.le)
      (mul_le_mul_of_nonneg_left (mem_closedBall'.1 (hq hz)) hb.le)
  have hle : seedThreshold n p ≤ a * seedThreshold n p + b * s :=
    le_trans hx ((infinite_orbit_iff_seedThreshold_le hn).1
      (infinite_orbit_of_activeCenters_subset_closedBall hn'
        (infinite_orbit_seedThreshold hn p) hsub))
  apply le_of_mul_le_mul_left _ hb
  linear_combination hle + seedThreshold n p * hab

/-- At a local minimum with transcendental value, the closure of the active centers
contains a transcendental point on the enclosing circle. -/
theorem exists_not_isAlgebraic_contact_of_isLocalMin_seedThreshold
    (hn : (infiniteRadii n).Nonempty) (hmin : IsLocalMin (seedThreshold n) p)
    (hr : ¬ IsAlgebraic ℚ (seedThreshold n p)) :
    ∃ a ∈ closure (activeCenters n (seedThreshold n p) p) ∩ sphere p (seedThreshold n p),
      ¬ IsAlgebraic ℚ a := by
  let r := seedThreshold n p
  let K := closure (activeCenters n r p)
  have hsub : K ⊆ closedBall p r :=
    closure_minimal (activeCenters_subset_closedBall (order_ne_zero_of_nonempty hn))
      isClosed_closedBall
  have hc := (isCompact_closedBall p r).of_isClosed_subset isClosed_closure hsub
  have hleast : IsLeast {s : ℝ | ∃ q : ℂ, K ⊆ closedBall q s} r :=
    ⟨⟨p, hsub⟩, fun _ ⟨q, hq⟩ ↦ (isLeast_enclosing_radius_of_isLocalMin_seedThreshold hn hmin).2
      ⟨q, subset_closure.trans hq⟩⟩
  by_contra! h
  exact hr (isAlgebraic_of_isLeast_enclosing_radius hc hsub hleast h)

end TDCSG.CriticalRadius

end

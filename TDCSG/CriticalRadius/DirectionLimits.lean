/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionAtlas
public import TDCSG.CriticalRadius.SegmentLevels
import TDCSG.Family.FrameReturnTube
import TDCSG.Family.OddFrameHeight

/-!
# Independent short shifts at limits of critical orbits

At a transcendental critical radius, an infinite critical seed has independent
arbitrarily short shifts at every larger radius exactly when some point reached
by finitely many steps of taking a critical orbit limit has such shifts already
at the critical radius.

In their absence, one transverse chart controls all seeds in the intersection
of the larger orbit closures. This gives criteria for algebraicity using spin
returns, line covers and algebraic points.
-/

public section

open Relation Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {p z : ℂ}

local notation "R" => criticalRadius n
local notation "D" => (⋂ t > R, closure (orbit n n t t p))
local notation "L" => (fun x y ↦ y ∈ closure (orbit n n R R x))

private theorem mem_iInter_closure_orbit_self (n : ℕ) (p : ℂ) :
    p ∈ ⋂ t > criticalRadius n, closure (orbit n n t t p) :=
  mem_iInter₂.mpr fun _ _ ↦ subset_closure (mem_orbit_self _ _ _ _ _)

/-- Each finite sequence of critical orbit limits lands in every larger
orbit closure of the starting point. -/
theorem mem_iInter_closure_orbit_of_reflTransGen (hn : n ≠ 0)
    (hz : ReflTransGen L p z) : z ∈ D := by
  induction hz with
  | refl => exact mem_iInter_closure_orbit_self n p
  | tail _ hxy ih => exact closure_orbit_subset_iInter_closure_orbit hn ih hxy

variable (htr : Transcendental ℚ (criticalRadius n))
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)

section
include htr hp

/-- Independent short shifts at the seed at all larger radii are equivalent
to independent short shifts at the critical radius at a point common to all
the larger orbit closures. -/
theorem forall_gt_hasSmallFrameBasis_iff_exists_mem_iInter_closure_orbit :
    (∀ s > R, HasSmallFrameBasis n s p) ↔ ∃ z ∈ D, HasSmallFrameBasis n R z := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  constructor
  · intro hall
    by_contra! hbase
    obtain ⟨s, hs, U, f, g, V, hsub, hc, -⟩ :=
      exists_gt_segmentChart_iInter_closure_orbit htr hp hbase
    exact hc.not_hasSmallFrameBasis hn le_rfl (hsub (mem_iInter_closure_orbit_self n p)) (hall s hs)
  · rintro ⟨z, hz, hb⟩ s hs
    obtain ⟨u, hu, hus⟩ := exists_between hs
    exact (hb.mono hu.le).of_mem_closure_orbit hn (mem_iInter₂.mp hz u hu) hus

/-- If no finite sequence of critical orbit limits reaches independent short
shifts, these sequences exhaust the intersection of the larger orbit closures. -/
theorem iInter_closure_orbit_eq_reflTransGen_of_not_hasSmallFrameBasis
    (hbase : ∀ z, ReflTransGen L p z → ¬ HasSmallFrameBasis n R z) :
    D = {z | ReflTransGen L p z} := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  refine Subset.antisymm ?_ fun _ hz ↦ mem_iInter_closure_orbit_of_reflTransGen hn hz
  exact iInter_closure_orbit_subset_of_not_hasSmallFrameBasis htr hp
    (fun _ hx _ hy ↦ ReflTransGen.tail hx hy) hbase ReflTransGen.refl

/-- To detect independent short shifts at every larger radius, it suffices
and is necessary to reach them at the critical radius in finitely many steps
of taking orbit limits. The sequence can be empty. -/
theorem forall_gt_hasSmallFrameBasis_iff_exists_reflTransGen_closure_orbit :
    (∀ s > R, HasSmallFrameBasis n s p) ↔ ∃ z, ReflTransGen L p z ∧ HasSmallFrameBasis n R z := by
  rw [forall_gt_hasSmallFrameBasis_iff_exists_mem_iInter_closure_orbit htr hp]
  constructor
  · rintro ⟨z, hz, hb⟩
    by_contra! hbase
    rw [iInter_closure_orbit_eq_reflTransGen_of_not_hasSmallFrameBasis htr hp hbase] at hz
    exact hbase z hz hb
  · rintro ⟨z, hz, hb⟩
    have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
    exact ⟨z, mem_iInter_closure_orbit_of_reflTransGen hn hz, hb⟩

end

variable (hbase : ∀ z ∈ ⋂ t > criticalRadius n, closure (orbit n n t t p),
  ¬ HasSmallFrameBasis n (criticalRadius n) z)
include hp hbase

/-- A spin return other than a sign at every larger radius forces algebraicity.
Both the phase and the seed in the intersection may vary with the radius. -/
theorem isAlgebraic_criticalRadius_of_spinReturn_on_iInter_closure_orbit
    (hspin : ∀ s > R, ∃ z ∈ D, ∃ a, HasApproximateSpinReturn n s z a ∧ a ^ 2 ≠ 1) :
    IsAlgebraic ℚ R := by
  by_contra htr
  obtain ⟨s, hs, U, f, g, V, hsub, hc, -⟩ :=
    exists_gt_segmentChart_iInter_closure_orbit htr hp hbase
  obtain ⟨z, hz, a, ha, hne⟩ := hspin s hs
  have hz' := infinite_orbit_of_forall_gt_mem_closure_orbit hp (mem_iInter₂.mp hz)
  have hinf := hz'.mono (orbit_mono n n hs.le hs.le z)
  exact hne (sq_eq_one_iff.mpr ((hc.hasApproximateSpinReturn_iff le_rfl (hsub hz) hinf a).mp ha))

/-- If the seeds common to all larger orbit closures never admit a common
finite line cover at any larger radius, the critical radius is algebraic. -/
theorem isAlgebraic_criticalRadius_of_not_coveredByLines_on_iInter_closure_orbit
    (hline : ∀ s > R, ¬ CoveredByLines (⋃ z ∈ D, closure (orbit n n s s z))) :
    IsAlgebraic ℚ R := by
  by_contra htr
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨s, hs, U, f, g, V, hsub, hc, hzero⟩ :=
    exists_gt_segmentChart_iInter_closure_orbit htr hp hbase
  obtain ⟨T, -, hT⟩ := hc.exists_card_le_cover_level hn 0
  refine hline s hs ⟨T, fun y hy ↦ hT y ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
  have hlevel := hc.orbit_subset_level hn le_rfl (hsub hz)
  rw [hzero z hz] at hlevel
  exact closure_mono hlevel hyz

/-- Algebraic points in larger orbit closures force algebraicity even if
both the seed in the intersection and the point vary with the radius. -/
theorem isAlgebraic_criticalRadius_of_algebraic_point_on_iInter_closure_orbit
    (halg : ∀ s > R, ∃ z ∈ D, ∃ y ∈ closure (orbit n n s s z), IsAlgebraic ℚ y) :
    IsAlgebraic ℚ R := by
  by_contra htr
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨s, hs, U, f, g, V, hsub, hc, -⟩ :=
    exists_gt_segmentChart_iInter_closure_orbit htr hp hbase
  obtain ⟨z, hz, y, hy, ha⟩ := halg s hs
  have hz' := infinite_orbit_of_forall_gt_mem_closure_orbit hp (mem_iInter₂.mp hz)
  exact htr (isAlgebraic_criticalRadius_of_affine_mem_closure_orbit hz' hs.le
    (hc.not_hasSmallFrameBasis hn le_rfl (hsub hz)) hy (a := 0) isAlgebraic_zero
    (by simpa using ha))

/-- Algebraicity is equivalent to an algebraic point in every larger orbit
closure of the original seed. -/
theorem isAlgebraic_criticalRadius_iff_forall_gt_exists_algebraic_point_of_iInter :
    IsAlgebraic ℚ R ↔ ∀ s > R, ∃ y ∈ closure (orbit n n s s p), IsAlgebraic ℚ y := by
  have hpD := mem_iInter_closure_orbit_self n p
  constructor
  · intro hr s hs
    obtain ⟨y, hy, ha⟩ :=
      (isAlgebraic_criticalRadius_iff_exists_algebraic_mem_closure_orbit hp (hbase p hpD)).mp hr
    exact ⟨y, closure_mono (orbit_mono n n hs.le hs.le p) hy, ha⟩
  · exact fun h ↦ isAlgebraic_criticalRadius_of_algebraic_point_on_iInter_closure_orbit
      hp hbase fun s hs ↦ ⟨p, hpD, h s hs⟩

end TDCSG.CriticalRadius

end

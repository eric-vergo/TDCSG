/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameBall
public import TDCSG.CriticalRadius.SegmentRigidity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Order.Interval.Set.Infinite
import TDCSG.CriticalRadius.MinimalDichotomy
import TDCSG.CriticalRadius.MinimalInterior
import TDCSG.CriticalRadius.WidthContacts
import TDCSG.Family.ContactField
import TDCSG.Family.OddFrameHeight
import TDCSG.Family.SegmentContacts
import TDCSG.Family.SegmentLine

/-!
# Rigidity from an infinite critical orbit

Every infinite full orbit has a minimal strict set in its closure. When the orbit
has a uniform frame label on that set and the larger orbit closures shrink down
to it, reversibility at larger radii puts the original seed in the set.
For three or more supported heights, spin returns and odd-degree points at
larger radii give algebraicity criteria for the critical radius.
-/

public section

open Complex IntermediateField Metric Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r s δ : ℝ} {K : Set ℂ} {p V : ℂ}

/-- The closure of each infinite full orbit contains a minimal strict set. -/
theorem exists_minimalStrictSet_subset_closure_orbit (hp : (orbit n n r r p).Infinite) :
    ∃ K ⊆ closure (orbit n n r r p), IsMinimalStrictSet n r K := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨x, hx, hx'⟩ := hp.exists_notMem_finite (finite_orbit_inter_finite_strictOrbit hn hp)
  have hinf : ∀ y ∈ closure (orbit n n r r p), (orbit n n r r y).Infinite :=
    fun _ hy ↦ infinite_orbit_of_mem_closure_orbit hp hy
  have hc := (isCompact_setOf_infinite_orbit n r).of_isClosed_subset isClosed_closure
    (show closure (orbit n n r r p) ⊆ _ from fun y hy ↦ hinf y hy)
  refine exists_minimalStrictSet_subset hc hinf ?_ ⟨x, subset_closure hx, fun h ↦ hx' ⟨hx, h⟩⟩
  exact fun _ hy ↦ strictOrbit_subset_of_mem_closure hn
    (fun z hz ↦ (strictOrbit_subset_orbit n r z).trans (orbit_eq_of_mem hz).subset) hy

/-- A finite line cover of an orbit closure excludes independent small shifts
at every smaller radius. -/
theorem not_hasSmallFrameBasis_of_coveredByLines_closure_orbit (hn : n ≠ 0) (hrs : r < s)
    (hline : CoveredByLines (closure (orbit n n s s p))) : ¬ HasSmallFrameBasis n r p := by
  intro h
  have hball : closedBall p (s - r) ⊆ closure (orbit n n s s p) :=
    closedBall_subset_closure_orbit_of_forall_gt_hasSmallFrameBasis hn
      (fun _ ht ↦ h.mono ht.le) (fun _ _ ↦ subset_closure (mem_orbit_self _ _ _ _ _)) hrs
  have hpos := sub_pos.mpr hrs
  have hinf := (Ico_infinite Real.two_pi_pos).image
    (injOn_circleMap_of_abs_sub_le' (c := p) hpos.ne' (by rw [sub_zero]))
  apply hinf
  refine (hline.finite_inter_sphere p (s - r)).subset ?_
  rintro _ ⟨t, -, rfl⟩
  exact ⟨hball (circleMap_mem_closedBall p hpos.le t), circleMap_mem_sphere p hpos.le t⟩

/-- A common finite line cover and failure of independent small shifts persist
at one larger radius for every seed of a rigid minimal strict set. -/
theorem HasSegmentRigidity.exists_gt_not_hasSmallFrameBasis
    (h : HasSegmentRigidity n K) (hK : IsMinimalStrictSet n (criticalRadius n) K) :
    ∃ s > criticalRadius n, CoveredByLines (⋃ x ∈ K, closure (orbit n n s s x)) ∧
      ∀ x ∈ K, ¬ HasSmallFrameBasis n s x := by
  obtain ⟨t, ht, T, hT⟩ := h.covered
  obtain ⟨s, hs, hst⟩ := exists_between ht
  refine ⟨s, hs, ⟨T, ?_⟩, fun x hx ↦ ?_⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    exact hT y (mem_iUnion₂.mpr ⟨x, hx, closure_mono (orbit_mono n n hst.le hst.le x) hyx⟩)
  · exact not_hasSmallFrameBasis_of_coveredByLines_closure_orbit hK.order_ne_zero hst
      ⟨T, fun y hy ↦ hT y (mem_iUnion₂.mpr ⟨x, hx, hy⟩)⟩

variable (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) p v → ‖v‖ < δ → (v / V).im = 0)

include hp in
/-- For an infinite critical orbit without independent small shifts, the radius
is algebraic exactly when the orbit closure contains an algebraic point. -/
theorem isAlgebraic_criticalRadius_iff_exists_algebraic_mem_closure_orbit
    (hbase : ¬ HasSmallFrameBasis n (criticalRadius n) p) :
    IsAlgebraic ℚ (criticalRadius n) ↔
      ∃ y ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) p), IsAlgebraic ℚ y := by
  constructor
  · intro hr
    obtain ⟨L, hsub, hL⟩ := exists_minimalStrictSet_subset_closure_orbit hp
    obtain ⟨T, hT⟩ := coveredByLines_closure_orbit_of_not_hasSmallFrameBasis hp hbase
    have hline : CoveredByLines L := ⟨T, fun x hx ↦ hT x (hsub hx)⟩
    obtain ⟨y, hy, ha⟩ :=
      (hL.isAlgebraic_criticalRadius_iff_exists_algebraic_point hline).mp hr
    exact ⟨y, hsub hy, ha⟩
  · rintro ⟨y, hy, ha⟩
    exact isAlgebraic_criticalRadius_of_affine_mem_closure_orbit hp le_rfl hbase hy
      (a := 0) isAlgebraic_zero (by simpa using ha)

include hp hV hδ hdir in
/-- If the squared transcendental critical radius lies outside the seed height
field, the entire orbit closure is a rigid minimal strict set. -/
theorem segmentRigidity_closure_orbit_of_sq_notMem_adjoin_frame_height
    (htr : Transcendental ℚ (criticalRadius n))
    (hsq : criticalRadius n ^ 2 ∉ (algebraicClosure ℚ ℝ)⟮(p / V).im⟯) :
    IsMinimalStrictSet n (criticalRadius n)
        (closure (orbit n n (criticalRadius n) (criticalRadius n) p)) ∧
      HasSegmentRigidity n (closure (orbit n n (criticalRadius n) (criticalRadius n) p)) := by
  obtain ⟨L, hsub, hL⟩ := exists_minimalStrictSet_subset_closure_orbit hp
  obtain ⟨T, hT⟩ := coveredByLines_closure_orbit_of_not_hasSmallFrameBasis hp
    (not_hasSmallFrameBasis_of_direction hV hδ hdir)
  have hline : CoveredByLines L := ⟨T, fun x hx ↦ hT x (hsub hx)⟩
  obtain ⟨f, hF⟩ := hL.exists_segmentFrameLabel_of_subset_closure_orbit hline htr hp hsub
    hV hδ hdir hsq
  obtain ⟨x, hx, -⟩ := hL.exists_infinite
  have hpL : p ∈ L := by
    rw [← hF.iInter_closure_orbit_eq hL hline hV hδ hdir hx]
    exact mem_iInter₂.mpr fun _ hs ↦ mem_closure_orbit_symm_of_lt hL.order_ne_zero hs (hsub hx)
  rw [hF.dense p hpL]
  exact ⟨hL, hF.hasSegmentRigidity hL hline hpL hV hδ hdir⟩

include hp in
/-- An infinite critical orbit without independent small shifts forces
algebraicity, a pair of boundary half-widths with algebraic sum on a normalized
switch ray from the original seed, or rigidity of its entire orbit closure. -/
theorem isAlgebraic_or_hasSwitchRayBoundaryPair_or_segmentRigidity_of_not_hasSmallFrameBasis
    (hbase : ¬ HasSmallFrameBasis n (criticalRadius n) p) :
    IsAlgebraic ℚ (criticalRadius n) ∨ HasSwitchRayBoundaryPair n {p} ∨
      IsMinimalStrictSet n (criticalRadius n)
          (closure (orbit n n (criticalRadius n) (criticalRadius n) p)) ∧
        HasSegmentRigidity n (closure (orbit n n (criticalRadius n) (criticalRadius n) p)) := by
  by_cases htr : IsAlgebraic ℚ (criticalRadius n)
  · exact .inl htr
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hp hbase
  refine .inr ?_
  by_cases hsq : criticalRadius n ^ 2 ∈ (algebraicClosure ℚ ℝ)⟮(p / V).im⟯
  · obtain ⟨a, c, hzero, hray, hfin, hpair⟩ :=
      exists_boundary_pair_of_sq_mem_adjoin_frame_height hp hV hδ hdir htr hsq
    exact .inl ⟨p, rfl, V, a, c, hV, hzero, hray, hfin, hpair⟩
  exact .inr (segmentRigidity_closure_orbit_of_sq_notMem_adjoin_frame_height
    hp hV hδ hdir htr hsq)

variable {S : Finset ℝ} {q : ℝ → ℚ}
    (hs : IsNormalizedWidthSupport (criticalRadius n) (-(p / V).im) S q) (hcard : 3 ≤ S.card)

include hp hV hδ hdir hs hcard

/-- Three supported heights suffice for rigidity of the entire seed orbit
closure at a transcendental critical radius. -/
theorem segmentRigidity_closure_orbit_of_three_le_card (htr : Transcendental ℚ (criticalRadius n)) :
    IsMinimalStrictSet n (criticalRadius n)
        (closure (orbit n n (criticalRadius n) (criticalRadius n) p)) ∧
      HasSegmentRigidity n (closure (orbit n n (criticalRadius n) (criticalRadius n) p)) :=
  segmentRigidity_closure_orbit_of_sq_notMem_adjoin_frame_height hp hV hδ hdir htr
    (sq_notMem_adjoin_frame_height_of_three_le_card hp hV hδ hdir hs hcard htr)

/-- With three supported heights, a spin return other than a sign at each
larger radius forces algebraicity. Both the point and the phase may vary. -/
theorem isAlgebraic_criticalRadius_of_three_le_card_of_spinReturn
    (hspin : ∀ s > criticalRadius n,
      ∃ x ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) p),
        ∃ a, HasApproximateSpinReturn n s x a ∧ a ^ 2 ≠ 1) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  obtain ⟨-, h⟩ := segmentRigidity_closure_orbit_of_three_le_card hp hV hδ hdir hs hcard htr
  obtain ⟨s, hs', hsign⟩ := h.spin
  obtain ⟨x, hx, a, ha, hne⟩ := hspin s hs'
  exact hne (sq_eq_one_iff.mpr ((hsign s ⟨hs'.le, le_rfl⟩ x hx a).mp ha))

/-- With three supported heights, odd-degree points in orbit closures at each
larger radius force algebraicity. Both the seed and the field may vary. -/
theorem isAlgebraic_criticalRadius_of_three_le_card_of_odd_point
    (hodd : ∀ s > criticalRadius n,
      ∃ x ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) p),
        ∃ y ∈ closure (orbit n n s s x),
          ∃ F : IntermediateField (algebraicClosure ℚ ℝ)⟮criticalRadius n⟯ ℝ,
            Odd (Module.finrank (algebraicClosure ℚ ℝ)⟮criticalRadius n⟯ F) ∧
            y.re ∈ F ∧ y.im ∈ F) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  obtain ⟨hK, h⟩ := segmentRigidity_closure_orbit_of_three_le_card hp hV hδ hdir hs hcard htr
  obtain ⟨s, hs', -, hb⟩ := h.exists_gt_not_hasSmallFrameBasis hK
  obtain ⟨x, hx, y, hy, F, hF, hre, him⟩ := hodd s hs'
  exact htr (isAlgebraic_criticalRadius_of_odd_mem_closure_orbit (hK.infinite x hx)
    hs'.le (hb x hx) hy hF hre him)

/-- With three supported heights, algebraicity is equivalent to the existence
of an algebraic point in each larger orbit closure, possibly varying with radius. -/
theorem isAlgebraic_criticalRadius_iff_forall_gt_exists_algebraic_point_of_three_le_card :
    IsAlgebraic ℚ (criticalRadius n) ↔ ∀ s > criticalRadius n,
      ∃ y ∈ closure (orbit n n s s p), IsAlgebraic ℚ y := by
  constructor
  · intro hr s hlt
    obtain ⟨y, hy, ha⟩ := (isAlgebraic_criticalRadius_iff_exists_algebraic_mem_closure_orbit hp
      (not_hasSmallFrameBasis_of_direction hV hδ hdir)).mp hr
    exact ⟨y, closure_mono (orbit_mono n n hlt.le hlt.le p) hy, ha⟩
  · intro hall
    by_contra htr
    obtain ⟨hK, h⟩ := segmentRigidity_closure_orbit_of_three_le_card hp hV hδ hdir hs hcard htr
    obtain ⟨s, hlt, -, hb⟩ := h.exists_gt_not_hasSmallFrameBasis hK
    obtain ⟨y, hy, ha⟩ := hall s hlt
    have hbase := hb p (subset_closure (mem_orbit_self _ _ _ _ _))
    exact htr (isAlgebraic_criticalRadius_of_affine_mem_closure_orbit hp hlt.le hbase hy
      (a := 0) isAlgebraic_zero (by simpa using ha))

end TDCSG.CriticalRadius

end

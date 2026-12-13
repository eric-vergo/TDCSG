/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentAction
public import TDCSG.CriticalRadius.SegmentTrap
import TDCSG.CriticalRadius.LineDichotomy
import TDCSG.CriticalRadius.ShiftLines
import TDCSG.Family.ContactField
import TDCSG.Family.SegmentLine

/-!
# Rigidity of minimal strict sets covered by lines

At a transcendental critical radius, membership of the squared radius in the
field of a seed height gives a pair of boundary heights with algebraic sum of
half-widths. Outside this field, a uniform frame label gives full invariance
and arbitrarily thin supercritical trapping neighborhoods.
-/

@[expose] public section

open IntermediateField Metric Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

/-- A normalized switch ray from the set has positive and negative boundary
heights whose half-widths have algebraic sum. -/
def HasSwitchRayBoundaryPair (n : ℕ) (K : Set ℂ) : Prop :=
  ∃ p ∈ K, ∃ (V : ℂ) (a c : ℕ → ℂ),
    ‖V‖ = 1 ∧ a 0 = c 0 ∧ IsSwitchRay n (criticalRadius n) p a c ∧
    (range fun i ↦ ((a i - p) / V).im).Finite ∧
    ∃ u ∈ boundarySliceHeights (criticalRadius n) p V a,
    ∃ w ∈ boundarySliceHeights (criticalRadius n) p V a,
      0 < u ∧ w < 0 ∧ u ^ 2 < criticalRadius n ^ 2 ∧ w ^ 2 < criticalRadius n ^ 2 ∧
      IsAlgebraic ℚ (√(criticalRadius n ^ 2 - u ^ 2) + √(criticalRadius n ^ 2 - w ^ 2))

/-- A uniform frame label gives dense critical orbits. The supercritical orbit
closures converge down to the set and share a finite line cover inside every positive
neighborhood of the set. Only the spin phases `1` and `-1` return approximately
throughout a common interval of radii starting at the critical radius. -/
structure HasSegmentRigidity (n : ℕ) (K : Set ℂ) : Prop where
  label : ∃ p ∈ K, ∃ f : ℂ → ℂ, IsSegmentFrameLabel n (criticalRadius n) K p f
  limit : ∀ x ∈ K, (⋂ s > criticalRadius n, closure (orbit n n s s x)) = K
  near : ∀ η > 0, ∃ s > criticalRadius n,
    CoveredByLines (⋃ x ∈ K, closure (orbit n n s s x)) ∧
      (⋃ x ∈ K, closure (orbit n n s s x)) ⊆ cthickening η K
  spin : ∃ s > criticalRadius n, ∀ t ∈ Icc (criticalRadius n) s, ∀ x ∈ K,
    ∀ a, HasApproximateSpinReturn n t x a ↔ a = 1 ∨ a = -1

variable {n : ℕ} {r δ : ℝ} {K : Set ℂ} {p V : ℂ} {f : ℂ → ℂ}

/-- The full critical orbit of each point of a rigid set is dense in the set. -/
theorem HasSegmentRigidity.closure_orbit_eq (h : HasSegmentRigidity n K)
    {x : ℂ} (hx : x ∈ K) : closure (orbit n n (criticalRadius n) (criticalRadius n) x) = K := by
  obtain ⟨p, hp, f, hF⟩ := h.label
  exact hF.dense x hx

/-- Every full move at the critical radius preserves the rigid set. -/
theorem HasSegmentRigidity.orbit_subset (h : HasSegmentRigidity n K)
    {x : ℂ} (hx : x ∈ K) : orbit n n (criticalRadius n) (criticalRadius n) x ⊆ K := by
  rw [← h.closure_orbit_eq hx]
  exact subset_closure

/-- The orbit closures from all points of a rigid set share a finite line cover
at some radius strictly above the critical radius. -/
theorem HasSegmentRigidity.covered (h : HasSegmentRigidity n K) :
    ∃ s > criticalRadius n, CoveredByLines (⋃ x ∈ K, closure (orbit n n s s x)) := by
  obtain ⟨s, hs, hcov, -⟩ := h.near 1 zero_lt_one
  exact ⟨s, hs, hcov⟩

/-- At a common larger radius, every orbit closure from the set lies in an
arbitrarily small closed neighborhood of it and shares a finite line cover. -/
theorem IsSegmentFrameLabel.exists_gt_coveredByLines_and_subset_cthickening
    (hF : IsSegmentFrameLabel n r K p f) (hK : IsMinimalStrictSet n r K)
    (hline : CoveredByLines K) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n r p v → ‖v‖ < δ → (v / V).im = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ s > r, CoveredByLines (⋃ x ∈ K, closure (orbit n n s s x)) ∧
      (⋃ x ∈ K, closure (orbit n n s s x)) ⊆ cthickening η K := by
  obtain ⟨ε₀, hε₀, htrap⟩ :=
    hF.exists_pos_invariant_segmentCollar_of_label hK hline hV hδ hdir
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min hε₀ hη)
  obtain ⟨⟨T, hT⟩, hsub, hnear, s, hs, hinv⟩ := htrap ε ⟨hε, hlt.trans_le (min_le_left ..)⟩
  let L := ⋃ l ∈ T, realAffineLine l
  have hL : IsClosed L := isClosed_biUnion_finset fun l _ ↦ isClosed_realAffineLine l
  have hcover : segmentCollar K f V ε ⊆ L := by
    intro y hy
    obtain ⟨l, hl, t, ht⟩ := hT y hy
    exact mem_iUnion₂.mpr ⟨l, hl, t, ht.symm⟩
  refine ⟨s, hs, ⟨T, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    obtain ⟨l, hl, t, ht⟩ := mem_iUnion₂.mp
      (closure_minimal ((hinv x (hsub hx)).trans hcover) hL hyx)
    exact ⟨l, hl, t, ht.symm⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    exact cthickening_mono (hlt.le.trans (min_le_right ..)) K
      (closure_minimal ((hinv x (hsub hx)).trans hnear) isClosed_cthickening hyx)

/-- The intersection of all orbit closures at larger radii from any point of
the labeled set is exactly that set. -/
theorem IsSegmentFrameLabel.iInter_closure_orbit_eq
    (hF : IsSegmentFrameLabel n r K p f) (hK : IsMinimalStrictSet n r K)
    (hline : CoveredByLines K) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n r p v → ‖v‖ < δ → (v / V).im = 0)
    {x : ℂ} (hx : x ∈ K) :
    (⋂ s > r, closure (orbit n n s s x)) = K := by
  refine Subset.antisymm ?_ (subset_iInter₂ fun s hs ↦ ?_)
  · calc
      (⋂ s > r, closure (orbit n n s s x)) ⊆ ⋂ η > (0 : ℝ), cthickening η K := by
        refine subset_iInter₂ fun η hη y hy ↦ ?_
        obtain ⟨s, hs, -, hsub⟩ :=
          hF.exists_gt_coveredByLines_and_subset_cthickening hK hline hV hδ hdir hη
        exact hsub (mem_iUnion₂.mpr ⟨x, hx, mem_iInter₂.mp hy s hs⟩)
      _ = K := (closure_eq_iInter_cthickening K).symm.trans hK.compact.isClosed.closure_eq
  · rw [← hF.dense x hx]
    exact closure_mono (orbit_mono n n hs.le hs.le x)

/-- A uniform frame label based at a seed of the minimal set yields rigidity
when all short shifts share a direction. -/
theorem IsSegmentFrameLabel.hasSegmentRigidity
    (hF : IsSegmentFrameLabel n (criticalRadius n) K p f)
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)
    (hp : p ∈ K) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) p v → ‖v‖ < δ → (v / V).im = 0) :
    HasSegmentRigidity n K where
  label := ⟨p, hp, f, hF⟩
  limit _ hx := hF.iInter_closure_orbit_eq hK hline hV hδ hdir hx
  near _ hη := hF.exists_gt_coveredByLines_and_subset_cthickening hK hline hV hδ hdir hη
  spin := hF.exists_gt_hasApproximateSpinReturn_iff hK hline hV hδ hdir

/-- Excluding the squared radius from the seed height field gives a uniform
frame label and supercritical trapping for a line-covered minimal strict set. -/
theorem IsMinimalStrictSet.segmentRigidity_of_sq_notMem_adjoin_frame_height
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)
    (hp : p ∈ K) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) p v → ‖v‖ < δ → (v / V).im = 0)
    (htr : Transcendental ℚ (criticalRadius n))
    (hsq : criticalRadius n ^ 2 ∉ (algebraicClosure ℚ ℝ)⟮(p / V).im⟯) :
    HasSegmentRigidity n K := by
  obtain ⟨f, hF⟩ := hK.exists_segmentFrameLabel hline htr hp hV hδ hdir hsq
  exact hF.hasSegmentRigidity hK hline hp hV hδ hdir

/-- A line-covered minimal strict set at the critical radius forces algebraicity,
a boundary pair on a normalized switch ray, or a uniform frame label with
supercritical trapping. -/
theorem IsMinimalStrictSet.isAlgebraic_or_hasSwitchRayBoundaryPair_or_segmentRigidity
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K) :
    IsAlgebraic ℚ (criticalRadius n) ∨ HasSwitchRayBoundaryPair n K ∨ HasSegmentRigidity n K := by
  by_cases hR : IsAlgebraic ℚ (criticalRadius n)
  · exact .inl hR
  obtain ⟨p, hp, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  have hinf := hK.infinite p hp
  obtain ⟨V, δ, hV, hδ, hdir⟩ :=
    exists_direction_of_not_hasSmallFrameBasis hK.order_ne_zero hinf hbase
  refine .inr ?_
  by_cases hsq : criticalRadius n ^ 2 ∈ (algebraicClosure ℚ ℝ)⟮(p / V).im⟯
  · obtain ⟨a, c, hzero, hray, hfin, hpair⟩ :=
      exists_boundary_pair_of_sq_mem_adjoin_frame_height hinf hV hδ hdir hR hsq
    exact .inl ⟨p, hp, V, a, c, hV, hzero, hray, hfin, hpair⟩
  · exact .inr (hK.segmentRigidity_of_sq_notMem_adjoin_frame_height hline hp hV hδ hdir hR hsq)

/-- At least three normalized support heights at a seed of a line-covered
minimal strict set with transcendental radius force the rigid case. -/
theorem IsMinimalStrictSet.segmentRigidity_of_three_le_card
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)
    (hp : p ∈ K) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) p v → ‖v‖ < δ → (v / V).im = 0)
    {S : Finset ℝ} {q : ℝ → ℚ}
    (hs : IsNormalizedWidthSupport (criticalRadius n) (-(p / V).im) S q)
    (hcard : 3 ≤ S.card) (htr : Transcendental ℚ (criticalRadius n)) :
    HasSegmentRigidity n K :=
  hK.segmentRigidity_of_sq_notMem_adjoin_frame_height hline hp hV hδ hdir htr
    (sq_notMem_adjoin_frame_height_of_three_le_card (hK.infinite p hp) hV hδ hdir hs hcard htr)

end TDCSG.CriticalRadius

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ShiftLines
public import TDCSG.Family.FramePair
public import TDCSG.Family.SegmentCrossing
import TDCSG.CriticalRadius.StrictThickening
import TDCSG.Family.SegmentLine

/-!
# Crossings and boundary heights at the critical radius

A crossing of two segments in a line-covered minimal strict set gives two limiting
frame factors. If the critical radius is transcendental, a normalized switch ray
from a seed in the minimal set then has two boundary heights with algebraic sum of half-widths.
-/

@[expose] public section

open Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

/-- A crossing in a line-covered minimal strict set at the critical radius forces
algebraicity of the radius or a boundary pair on a normalized switch ray. -/
theorem IsMinimalStrictSet.isAlgebraic_or_exists_boundary_pair_of_crossing
    {n : ℕ} {K : Set ℂ} {z x y : ℂ} (hK : IsMinimalStrictSet n (criticalRadius n) K)
    (hline : CoveredByLines K) (hx : segment ℝ z x ⊆ K) (hy : segment ℝ z y ⊆ K)
    (hcross : determinant (x - z) (y - z) ≠ 0) :
    IsAlgebraic ℚ (criticalRadius n) ∨ ∃ p ∈ K, ∃ (V : ℂ) (a c : ℕ → ℂ),
      ‖V‖ = 1 ∧ a 0 = c 0 ∧ IsSwitchRay n (criticalRadius n) p a c ∧
      (range fun i ↦ ((a i - p) / V).im).Finite ∧
      ∃ u ∈ boundarySliceHeights (criticalRadius n) p V a,
      ∃ w ∈ boundarySliceHeights (criticalRadius n) p V a,
      0 < u ∧ w < 0 ∧ u ^ 2 < criticalRadius n ^ 2 ∧ w ^ 2 < criticalRadius n ^ 2 ∧
      IsAlgebraic ℚ (√(criticalRadius n ^ 2 - u ^ 2) + √(criticalRadius n ^ 2 - w ^ 2)) := by
  obtain ⟨p, hp, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  have hinf := hK.infinite p hp
  obtain ⟨α, β, ha, hb, hab⟩ := exists_frame_overlap_of_segments hinf hbase
    (hx.trans (hK.subset_closure_orbit hp)) (hy.trans (hK.subset_closure_orbit hp)) hcross
  rcases isAlgebraic_or_exists_boundary_pair_of_frame_overlap hinf hbase ha hb hab with
    hR | ⟨-, hpair⟩
  · exact .inl hR
  · obtain ⟨V, δ, hV, hδ, hdir⟩ :=
      exists_direction_of_not_hasSmallFrameBasis hK.order_ne_zero hinf hbase
    obtain ⟨a, c, hzero, hray, hfin, hpair⟩ := hpair V δ hV hδ hdir
    exact .inr ⟨p, hp, V, a, c, hV, hzero, hray, hfin, hpair⟩

end TDCSG.CriticalRadius

end

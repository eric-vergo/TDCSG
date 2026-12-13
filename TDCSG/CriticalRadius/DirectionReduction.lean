/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AtlasFrames
public import TDCSG.CriticalRadius.DirectionAtlas
import TDCSG.Family.FrameReturnTube

/-!
# A reduction using the translation parts of reachable frames

The small shift alternative gives a disk of limiting translation endpoints.
The segment atlas alternative gives a finite cover of all reachable frame
translation parts by algebraic lines at one larger radius.
-/

public section

open Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

/-- The critical radius is algebraic, some infinite critical seed has a disk
of limiting translation endpoints at each larger radius, or all reachable
frame translation parts at one larger radius lie on finitely many algebraic lines. -/
theorem isAlgebraic_or_hasSmallFrameBasis_or_coveredByAlgebraicLines (n : ℕ) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      (∃ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
        HasSmallFrameBasis n (criticalRadius n) p ∧
        ∀ t > criticalRadius n, closedBall p (t - criticalRadius n) ⊆
          closure (frameEndpoints n t p 1)) ∨
      ∃ t > criticalRadius n,
        CoveredByAlgebraicLines {b : ℂ | ∃ p α, ReachableFrame n t p (α, b)} := by
  rcases isAlgebraic_or_hasSmallFrameBasis_or_segmentAtlas n with h | ⟨p, hp, hb⟩ | ⟨s, hs, h⟩
  · exact .inl h
  · refine .inr (.inl ⟨p, hp, hb, fun t ht ↦ ?_⟩)
    exact closedBall_subset_closure_frameEndpoints_of_forall_gt_hasSmallFrameBasis
      (fun _ hu ↦ hb.mono hu.le) norm_one
      (fun u _ ↦ subset_closure (mem_frameEndpoints_self n u p)) ht
  · obtain ⟨t, ht, hts⟩ := exists_between hs
    exact .inr (.inr ⟨t, ht, h.coveredByAlgebraicLines_frameTranslations hts⟩)

end TDCSG.CriticalRadius

end

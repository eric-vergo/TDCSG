/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Convex.Segment
public import TDCSG.Group
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Clipping segments by strict disk moves

Pulling a segment back through a rotation, intersecting it with the open disk and taking
the closure gives either the empty set or another segment, possibly a singleton.
-/

public section

open Metric Set

namespace TDCSG.CriticalRadius

private theorem exists_segment_of_closed_convex_subset_segment {S : Set ℂ} {a b : ℂ}
    (hne : S.Nonempty) (hc : IsClosed S) (hv : Convex ℝ S) (hsub : S ⊆ segment ℝ a b) :
    ∃ x y, S = segment ℝ x y := by
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap a b
  let T := Icc (0 : ℝ) 1 ∩ f ⁻¹' S
  have hT : IsCompact T := isCompact_Icc.inter_right (hc.preimage AffineMap.lineMap_continuous)
  rw [segment_eq_image_lineMap] at hsub
  have hne' : T.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨t, ht, rfl⟩ := hsub hz
    exact ⟨t, ht, hz⟩
  obtain ⟨u, hu⟩ := hT.exists_isLeast hne'
  obtain ⟨v, hv'⟩ := hT.exists_isGreatest hne'
  refine ⟨f u, f v, Subset.antisymm ?_ (hv.segment_subset hu.1.2 hv'.1.2)⟩
  rw [← image_segment]
  intro z hz
  obtain ⟨t, ht, rfl⟩ := hsub hz
  have ht' : t ∈ T := ⟨ht, hz⟩
  exact ⟨t, Icc_subset_segment ⟨hu.2 ht', hv'.2 ht'⟩, rfl⟩

/-- Closing the part of a segment pulled back by a strict disk move gives either
the empty set or a segment. -/
theorem closure_ball_inter_rotation_preimage_segment (n : ℕ) (c : ℂ) (r : ℝ) (a b : ℂ) :
    closure (ball c r ∩ rotation n c ⁻¹' segment ℝ a b) = ∅ ∨
      ∃ x y, closure (ball c r ∩ rotation n c ⁻¹' segment ℝ a b) = segment ℝ x y := by
  let e := rotationIsometry n c
  let f := e.symm.toRealAffineIsometryEquiv.toAffineIsometry.toAffineMap
  have he : rotation n c ⁻¹' segment ℝ a b = segment ℝ (f a) (f b) :=
    (e.toEquiv.image_symm_eq_preimage _).symm.trans (image_segment ℝ f a b)
  rw [he]
  rcases eq_empty_or_nonempty (closure (ball c r ∩ segment ℝ (f a) (f b))) with h | h
  · exact .inl h
  refine .inr (exists_segment_of_closed_convex_subset_segment h isClosed_closure
    ((convex_ball c r).inter (convex_segment (f a) (f b))).closure
    (closure_minimal inter_subset_right ?_))
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

end TDCSG.CriticalRadius

end

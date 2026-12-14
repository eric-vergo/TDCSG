/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.GoldenCorrelationCrop

open Filter Set TDCSG.Five TDCSG.Five.Label TDCSG.Five.GoldenCorrelation
open scoped goldenRatio

#print axioms class_pair_iff
#print axioms multiplicity_eq
#print axioms exists_pairResidue_iff
#print axioms characterSum_sq
#print axioms characterSum_sq_range
#print axioms transform_multiplicity
#print axioms proj_growingDiagonal
#print axioms proj_enlargedDiagonal
#print axioms tendsto_internal_growingDiagonal
#print axioms mem_endpointWindow_univ_iff
#print axioms depthImage_subset_endpointWindow
#print axioms pairStarts_enlargedDiagonal_eq_empty
#print axioms enlargedDiagonal_gap
#print axioms pairStarts_growingDiagonal_nonempty
#print axioms eventually_positive_missing
#print axioms encard_cropPairs_penroseWindow
#print axioms encard_cropPairs_penroseSide

-- The forbidden crop displacement already fails in the original signed-depth image.
example (r : ℝ) (N j : ℕ) :
    pairStarts (depthImage r N) ((φ : ℂ) ^ 4 * proj (growingDiagonal j)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := depthImage_subset_endpointWindow r N
  have hx' : x ∈ pairStarts (endpointWindow univ) ((φ : ℂ) ^ 4 * proj (growingDiagonal j)) :=
    ⟨h hx.1, h hx.2⟩
  simp only [pairStarts_enlargedDiagonal_eq_empty, mem_empty_iff_false] at hx'

-- The coefficient witness works for every positive covolume and permits strict and closed ties.
example {W : Set ℂ} (hW : IsCompact W) (h0 : 0 ∈ interior W) {V : ℝ} (hV : 0 < V)
    (X : Set ℂ) (hXin : endpointWindow (interior W) ⊆ X) (hX : X ⊆ endpointWindow W) :
    ∀ᶠ j : ℕ in atTop, 0 < windowCoefficient W V (growingDiagonal j) ∧
      (pairStarts X (proj (growingDiagonal j))).Nonempty ∧
      pairStarts X ((φ : ℂ) ^ 4 * proj (growingDiagonal j)) = ∅ := by
  have hi : ∀ᶠ j : ℕ in atTop, internal (growingDiagonal j) ∈ interior W :=
    tendsto_internal_growingDiagonal.eventually (isOpen_interior.mem_nhds h0)
  filter_upwards [eventually_positive_missing hW h0 hV, hi] with j hj hj'
  have hp := pairStarts_growingDiagonal_nonempty hXin
    (j := j) ⟨0, h0, by simpa only [mem_preimage, zero_add] using hj'⟩
  refine ⟨hj.1, hp, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hx' : x ∈ pairStarts (endpointWindow W) ((φ : ℂ) ^ 4 * proj (growingDiagonal j)) :=
    ⟨hX hx.1, hX hx.2⟩
  simp only [pairStarts_enlargedDiagonal_eq_empty, mem_empty_iff_false] at hx'

-- This is a width-positive bin, with both ends of each pair required in the crop.
example (k : ℕ) (c : ℂ) :
    (cropPairs (penroseSide k) c 16 (proj (growingDiagonal 0)) (1 / 100)).encard ≤
      (cropPairs (penroseSide k) c (φ ^ 4 * 16 + 9)
        ((φ : ℂ) ^ 4 * proj (growingDiagonal 0)) (φ ^ 4 * (1 / 100))).encard :=
  encard_cropPairs_penroseSide k c 16 _ _

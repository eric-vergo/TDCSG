/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.Smoothing.DriftIndices

/-!
# Signed minima and registration controls on the actual logistic flags

Check with `lake env lean scripts/smoothing/DriftIndices.lean`.
-/

open Finset TDCSG.Smoothing.DriftIndices TDCSG.Smoothing.SlowResonance
open TDCSG.Walls.IndexedPulse

#print axioms peel
#print axioms lower_blocks
#print axioms terminal_flags
#print axioms terminal_indices
#print axioms minimum_blocks
#print axioms signed_cutoff
#print axioms TDCSG.Smoothing.DriftIndices.minimum
#print axioms exact_indices
#print axioms registered
#print axioms shifted
#print axioms ambiguity
#print axioms flat_curve

example :
    let attainable := fun d ↦ Set.range fun p : ℝ × ℝ ↦ #(indices d p.1 p.2)
    IsLeast (attainable (-1 / 100)) 6 ∧ IsLeast (attainable 0) 7 ∧
      IsLeast (attainable (1 / 100)) 7 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [show (-1 : ℝ) / 100 < 0 by norm_num] using minimum (d := -1 / 100) (by norm_num)
  · simpa using minimum (d := 0) (by norm_num)
  · have h := minimum (d := 1 / 100) (by norm_num)
    norm_num at h ⊢
    exact h

example :
    ambiguous (9 / 25) (-1 / 100) 31 3 ∧ ¬ambiguous (9 / 25) 0 31 3 ∧
      ¬ambiguous (9 / 25) (1 / 100) 31 3 := by
  rw [ambiguity (by norm_num), ambiguity (by norm_num), ambiguity (by norm_num)]
  norm_num

example :
    let d : ℝ := -1 / 100
    {i ∈ Icc 1 31 | short d (phaseThree d) i ≠ long d (phaseSix d) i} =
      {6, 7, 14, 15, 22, 23, 31} := by
  dsimp
  rw [shifted (by norm_num), exact_indices (by norm_num)]
  norm_num
  decide

example :
    curve (8 * (9 / 25)) (4 * |(-1 / 100 : ℝ)|) / |(-1 / 100 : ℝ)| = 8 ∧
      curve (8 * (9 / 25)) (4 * |(1 / 100 : ℝ)|) / |(1 / 100 : ℝ)| = 8 :=
  ⟨flat_curve (by norm_num) (by norm_num), flat_curve (by norm_num) (by norm_num)⟩

example :
    ambiguous (9 / 25) (-1 / 100) 31 3 ∧ ¬ambiguous (9 / 25) (-1 / 100) 32 3 ∧
    ambiguous (9 / 25) (1 / 100) 30 3 ∧ ¬ambiguous (9 / 25) (1 / 100) 31 3 := by
  simp only [signed_cutoff (t := 3) (d := -1 / 100) (by norm_num),
    signed_cutoff (t := 3) (d := 1 / 100) (by norm_num)]
  norm_num

example :
    ambiguous (9 / 25) (-1 / 10) 7 0 ∧ ¬ambiguous (9 / 25) (-1 / 10) 8 0 ∧
    ambiguous (9 / 25) (1 / 10) 6 0 ∧ ¬ambiguous (9 / 25) (1 / 10) 7 0 := by
  simp only [signed_cutoff (t := 0) (d := -1 / 10) (by norm_num),
    signed_cutoff (t := 0) (d := 1 / 10) (by norm_num)]
  norm_num

/-- At fixed common rise, a joint flip at 23 cancels, a lone flip at 19 does not. -/
example :
    let u : ℝ := 49 / 50
    let A := changes 31 (short 0 u) (short (1 / 100) u)
    let B := changes 31 (long 0 u) (long (1 / 100) u)
    let C := symmDiff (indices 0 u u) (indices (1 / 100) u u)
    23 ∈ A ∩ B ∧ 23 ∉ C ∧ 19 ∈ A \ B ∧ 19 ∈ C := by
  have h₀ := logistic (w := 9 / 25) (d := 0)
    (by norm_num) (by norm_num) (by norm_num) (49 / 50) (49 / 50)
  have h₁ := logistic (w := 9 / 25) (d := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (49 / 50) (49 / 50)
  simp only [indices, short, long, h₀.1, h₀.2, h₁.1, h₁.2, mem_symmDiff,
    mem_sdiff, mem_inter, changes, mem_filter, mem_range]
  norm_num [signal, bit, Int.fract]

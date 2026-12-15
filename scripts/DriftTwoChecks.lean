/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing

/-!
# Public checks of the two-loss and sharp forty-tick results
-/

open TDCSG.Smoothing
open DriftBands
open CollarTransport (flag)
open SlowResonance (logistic profile seed)

-- The words are the flags of the two actual logistic rotations on their common circle.
example (δ x y : ℝ) (hd : |δ| ≤ 1 / 10) :
    (List.ofFn fun i : Fin 40 ↦ flag 1 (seed (9 / 25) (x / 4)) 1 (profile (9 / 25) δ 3) i) =
      clockWord δ x 40 4 ∧
    (List.ofFn fun i : Fin 40 ↦ flag 1 (seed (9 / 25) (y / 8)) 1 (profile (9 / 25) δ 6) i) =
      clockWord δ y 40 8 := by
  obtain ⟨h₄, h₈⟩ := logistic (w := 9 / 25) (by norm_num) (by norm_num)
    (hd.trans (by norm_num)) x y
  exact ⟨by simp [clockWord, h₄], by simp [clockWord, h₈]⟩

-- The cut belongs to the same class as the drifts immediately to its right.
example : SameAfter 2 (24 / 925) (31 / 1000) 40 4 ∧
    SameAfter 2 (24 / 925) (31 / 1000) 40 8 := by
  rw [twice_deleted_iff (by norm_num) (by norm_num)]
  norm_num [Matches]

-- The cut distinguishes drifts even though the substitution thresholds agree.
example : threshold (1 / 50) = threshold (24 / 925) ∧
    ¬ (SameAfter 2 (1 / 50) (24 / 925) 40 4 ∧ SameAfter 2 (1 / 50) (24 / 925) 40 8) := by
  rw [twice_deleted_iff (by norm_num) (by norm_num)]
  norm_num [threshold, Matches]

-- Twenty-one alternating bits already distinguish the short-clock sets of the merging pair.
example : ¬ SameAfter 19 (-1 / 10) (-88 / 975) 40 4 := by
  let w := (List.replicate 10 [true, false]).flatten ++ [true]
  have hp : Attainable (-88 / 975) 40 4 w := by
    rw [attainable_iff_grid (a := 964) (b := 39) (by decide) (by decide) (by norm_num)]
    decide +kernel
  have hn : ¬ Attainable (-1 / 10) 40 4 w := by
    rw [attainable_iff_grid (a := 395) (b := 16) (by decide) (by decide) (by norm_num)]
    decide +kernel
  exact fun h ↦ hn ((h.test (by decide : w.length ≤ 40 - 19)).mpr hp)

example : ¬ Merger 19 40 ∧ Merger 20 40 :=
  ⟨not_merger_forty (by decide), (merger_forty_iff (by decide)).mpr (by decide)⟩

example : ¬ Merger 2 4 ∧ Merger 2 5 ∧ Merger 2 6 ∧ Merger 2 7 :=
  ⟨not_merger_before_five (by decide), merger_two_short (by decide) (by decide),
    merger_two_short (by decide) (by decide), merger_two_short (by decide) (by decide)⟩

-- The new length-42 cut includes its endpoint.
example : MarkedAfter 2 (88 / 1025) 42 4 [0, 1, 3, 4, 6, 39] ∧
    ¬ MarkedAfter 2 (43 / 500) 42 4 [0, 1, 3, 4, 6, 39] := by
  rw [marked_42_iff (by norm_num) (by norm_num), marked_42_iff (by norm_num) (by norm_num)]
  norm_num

#print axioms observedAfter_iff
#print axioms observedAfter_iff_prefix
#print axioms SameAfter.shorten
#print axioms attainable_iff_exists_observedAfter
#print axioms SameAfter.test
#print axioms after_iff
#print axioms twice_deleted_iff
#print axioms after_classes
#print axioms sublist_mixedPairs
#print axioms observedAfter_of_mixedPairs
#print axioms merger_forty_iff
#print axioms twenty_deletion_witness
#print axioms merger_two_short
#print axioms not_merger_before_five
#print axioms lift_span
#print axioms marked_42_iff
#print axioms separates_42

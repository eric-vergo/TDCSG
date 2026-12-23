/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered.Checks

/-- An intermediate-scale physical code with 72 intact readings and at least three seeds. -/
theorem intermediate_72 :
    ∃ A, Separated (1 / 10000) (3 / 40000) 1 71 A ∧
      Closed largeStay (1 / 10000) (3 / 40000) 1 71 A ∧ 3 ≤ A.card := by
  obtain ⟨A, hs, hc, hA⟩ := intermediate_lower (h := 1 / 10000) (ε := 3 / 40000)
    (n := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 4
  norm_num at hA
  exact ⟨A, hs, hc, by omega⟩

/-- A fine-scale physical code with 72 intact readings and at least eight seeds. -/
theorem fine_72 :
    ∃ A, Separated (1 / 10000) (1 / 100000) 1 71 A ∧
      Closed id (1 / 10000) (1 / 100000) 1 71 A ∧ 8 ≤ A.card := by
  obtain ⟨A, hs, hc, hA⟩ := fine_lower (h := 1 / 10000) (ε := 1 / 100000)
    (n := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 4
  norm_num at hA
  exact ⟨A, hs, hc, by omega⟩

private def signedScore (b : Bool) : ℚ := if b then 1 else -1

/-- Every deletion from a padded word has strictly positive proper centered prefixes. -/
theorem padded_two (i : ℕ) (hi : i < 68) :
    Positive signedScore ((padded true false false true [true, false]).eraseIdx i) := by
  apply positive_erase_padded
  · intro b
    cases b <;> norm_num [signedScore]
  · rfl
  · rfl
  · norm_num [mean, signedScore]
  · intro j
    rcases j with _ | _ | j <;> norm_num [mean, centered, signedScore]
  · simpa using hi

/-- Cyclic loss can collide at two positions whose linear survivors differ. -/
theorem cyclic_loss_changes_start :
    Clash [false, true, true] [true, false, true] ∧
      ([false, true, true].eraseIdx 2 ≠ [true, false, true].eraseIdx 2) := by
  refine ⟨⟨2, by decide, 2, by decide, 1, by decide⟩, by decide⟩

/-- A flat centered profile fails strict positivity. -/
theorem flat_profile : ¬ Positive (fun _ : Bool ↦ 0) [false, true] := by
  intro h
  have ht := h 1 (by decide) (by decide)
  norm_num [centered, total, mean] at ht

#print axioms exists_nonnegative_rotate
#print axioms Positive.eq_of_isRotated
#print axioms positive_erase_padded
#print axioms intermediate_lower
#print axioms fine_lower
#print axioms intermediate_72
#print axioms fine_72
#print axioms padded_two
#print axioms cyclic_loss_changes_start
#print axioms flat_profile

end TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered.Checks

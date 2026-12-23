/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Exact tests for the grid construction at zero -/

open TDCSG TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthGrid

namespace GrowthGridChecks

/-- The diagonal vectors repeat a ray. Exactly one pair on this ray survives. -/
theorem diagonal :
    point 1 Complex.I (2, 2) = 2 • point 1 Complex.I (1, 1) ∧
    (1, 1) ∈ primitivePairs 2 ∧ (2, 2) ∉ primitivePairs 2 ∧ (primitivePairs 2).card = 3 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [point]

/-- Both the width and the radius parameters attain the stated sufficient bounds. -/
theorem square :
    Bank (orbit 4 4 148 148 0) 8 ∧ Fits (orbit 4 4 148 148 0) 8 4 ∧
    ¬ Fits (orbit 4 4 148 148 0) 7 4 := by
  have h : Bank (orbit 4 4 148 148 0) 8 :=
    bank (N := 8) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact ⟨h, h.fits (by decide) (by decide), fun f ↦
    (by decide : ¬ 2 * 4 ≤ 7) (f.width (by decide))⟩

/-- Either order can be two, while the two half turns together fail the direction test. -/
theorem mixed :
    Fits (orbit 2 3 116 116 0) 4 2 ∧ Fits (orbit 3 2 116 116 0) 4 2 ∧
    ¬ 3 ≤ Nat.lcm 2 2 := by
  refine ⟨?_, ?_, by decide⟩ <;>
    exact fits (N := 6) (k := 2) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)

/-- No crystallographic restriction on the pair of orders is needed. -/
theorem five_seven (t : ℕ) (ht : 2 ≤ t) :
    Fits (orbit 5 7 (64 * t + 20) (64 * t + 20) 0) (2 * t ^ 2) (t ^ 2) := by
  apply fits (N := 4 * t) (by decide) (by decide) (by decide)
  · push_cast
    linarith
  · nlinarith
  · nlinarith

end GrowthGridChecks

#print axioms Supercritical.exists_local_translations_of_two_le
#print axioms Supercritical.exists_local_translations
#print axioms primitive_count
#print axioms bank_of_box
#print axioms bank
#print axioms fits
#print axioms GrowthGridChecks.diagonal
#print axioms GrowthGridChecks.square
#print axioms GrowthGridChecks.mixed
#print axioms GrowthGridChecks.five_seven

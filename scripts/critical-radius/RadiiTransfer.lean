/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# The group onset for unequal orders at a common radius

The group threshold for two orders is `TDCSG.Supercritical.infinite_GG_iff_firstRadius_le`. Here
are its two other forms, and tests at the orders five and ten.
-/

namespace RadiiTransfer

open TDCSG TDCSG.Supercritical Set

/-- The radii giving an infinite group form a closed ray with least element
`firstRadius m n`. -/
theorem infinite_radii_eq_Ici {m n : ℕ} (h : Admissible m n) :
    {r : ℝ | Infinite (GG m n r r)} = Ici (firstRadius m n) := by
  ext r
  exact infinite_GG_iff_firstRadius_le h

/-- Every smaller common radius gives a finite group. -/
theorem finite_iff_lt_firstRadius {m n : ℕ} {r : ℝ} (h : Admissible m n) :
    Finite (GG m n r r) ↔ r < firstRadius m n := by
  rw [← not_infinite_iff_finite, infinite_GG_iff_firstRadius_le h, not_le]

private theorem admissible_five_ten : Admissible 5 10 := by
  unfold Admissible
  decide

example : Infinite (GG 5 10 (firstRadius 5 10) (firstRadius 5 10)) :=
  (infinite_GG_iff_firstRadius_le admissible_five_ten).2 le_rfl

example {r : ℝ} (hr : r < firstRadius 5 10) : Finite (GG 5 10 r r) :=
  (finite_iff_lt_firstRadius admissible_five_ten).2 hr

#print axioms infinite_GG_iff_firstRadius_le
#print axioms infinite_radii_eq_Ici
#print axioms finite_iff_lt_firstRadius

end RadiiTransfer

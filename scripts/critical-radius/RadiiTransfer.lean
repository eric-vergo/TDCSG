/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# The group onset for unequal orders at a common radius

The mixed-order orbit threshold also gives the group threshold because a finite orbit
around each seed gives a uniform finite bound on the compact union. The disk radii
vary together. This implication uses the closed action and applies at contact.
-/

namespace RadiiTransfer

open TDCSG TDCSG.Supercritical Set

/-- The group at a common closed radius is infinite exactly from the first orbit radius. -/
theorem infinite_iff_firstRadius_le {m n : ℕ} {r : ℝ} (h : Admissible m n) :
    Infinite (GG m n r r) ↔ firstRadius m n ≤ r := by
  rw [TDCSG.Supercritical.infinite_GG_iff_exists_infinite_orbit]
  constructor
  · rintro ⟨p, hp⟩
    have hmem : p ∈ closedUnion r := by
      by_contra hp'
      have hsub : orbit m n r r p ⊆ {p} := by
        rintro _ ⟨g, hg, rfl⟩
        exact apply_eq_of_notMem_diskUnion hg hp'
      exact hp ((finite_singleton p).subset hsub)
    exact (hasInfinite_iff_firstRadius_le h).mp ⟨p, hmem, hp⟩
  · intro hr
    obtain ⟨p, -, hp⟩ := (hasInfinite_iff_firstRadius_le h).mpr hr
    exact ⟨p, hp⟩

/-- The radii giving an infinite group form a closed ray with least element
`firstRadius m n`. -/
theorem infinite_radii_eq_Ici {m n : ℕ} (h : Admissible m n) :
    {r : ℝ | Infinite (GG m n r r)} = Ici (firstRadius m n) := by
  ext r
  exact infinite_iff_firstRadius_le h

/-- Every smaller common radius gives a finite group. -/
theorem finite_iff_lt_firstRadius {m n : ℕ} {r : ℝ} (h : Admissible m n) :
    Finite (GG m n r r) ↔ r < firstRadius m n := by
  rw [← not_infinite_iff_finite, infinite_iff_firstRadius_le h, not_le]

private theorem admissible_five_ten : Admissible 5 10 := by
  unfold Admissible
  decide

example : Infinite (GG 5 10 (firstRadius 5 10) (firstRadius 5 10)) :=
  (infinite_iff_firstRadius_le admissible_five_ten).2 le_rfl

example {r : ℝ} (hr : r < firstRadius 5 10) : Finite (GG 5 10 r r) :=
  (finite_iff_lt_firstRadius admissible_five_ten).2 hr

#print axioms infinite_iff_firstRadius_le
#print axioms infinite_radii_eq_Ici
#print axioms finite_iff_lt_firstRadius

end RadiiTransfer

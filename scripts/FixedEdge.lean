/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.FixedEdge

/-! Controls for the two classes of repeated edge. -/

open TDCSG.Physics TDCSG.Physics.TorsionGraph TDCSG.Physics.TorsionSigned
open TDCSG.Physics.Tetrahedron TDCSG.Physics.Tetrahedron.Colour
open TDCSG.Physics.DoublingTensor TDCSG.Physics.FixedEdge

namespace FixedEdgeChecks

def weights (a b c : ℚ) : Colour → ℚ
  | row => a
  | column => b
  | difference => c

-- The original pattern survives. Changing the last local frame kills its gap.
example : coeff wiring (Fin 3) (pattern 0 0) = 42 ∧ coeff wiring (Fin 3) (pattern 0 1) = 0 := by
  rw [pattern_zero, original_coeff]
  exact ⟨rfl, excluded 0 1 (by decide)⟩

-- A zero total cancels the first reading. A row and a column give opposite signs.
example : gap wiring Unit (weights 1 1 (-2)) = 0 ∧
    gap (double wiring (.inr (0, 0))) Unit (weights 1 1 (-2)) = 395136 ∧
    gap (double wiring (.inr (1, 0))) (Fin 3) (weights 1 1 (-2)) = -790272 := by
  rw [gap_eq, double_eq, double_eq]
  norm_num [original, edge, weights, total, energy, pairs, triple]

variable (H : Type*) [Fintype H] [Nonempty H]

-- Every position works at zero total, even under the distinct-state constraint.
example (j : Edge 2) (w : Colour → ℚ) (ht : total w = 0) (hp : triple w ≠ 0) :
    AnonymousGraph.distinct (double wiring j)
        (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) ≠
      AnonymousGraph.distinct (double wiring j) (fun _ => blend w (projection (ZMod 49) H)) := by
  have h := (any_edge H w j ht).mpr hp
  rw [AnonymousGraph.gap_distinct _ _ _ (sizes 2).1] at h
  exact sub_ne_zero.mp (right_ne_zero_of_mul h)

/-- These are exactly the six positions that work for all nonzero-product weights. -/
theorem positions (j : Edge 2) :
    (∀ z, triple z ≠ 0 → gap (double wiring j) H z ≠ 0) ↔
      ∃ i, j = .inr (1, i) ∨ j = .inr (2, i) := by
  rw [universal_iff]
  revert j
  decide +kernel

/-- Repeating any noncolumn edge can destroy a nonzero sixteen-factor gap. -/
theorem obstruction (j : Edge 2) (hj : original j ≠ column) :
    gap wiring H (weights 2 2 (-1)) = -258048 ∧
      gap (double wiring j) H (weights 2 2 (-1)) = 0 := by
  rw [gap_eq, double_eq]
  norm_num [hj, weights, total, triple, pairs]

-- A missing colour cancels even at a universal position.
example : gap (double wiring (.inr (2, 2))) H (weights 1 (-1) 0) = 0 :=
  missing_gap _ _ _ (by norm_num [weights, triple])

private theorem energy_eq (w : Colour → ℚ) :
    energy w = pairs w ↔ w row = w column ∧ w column = w difference := by
  have h : 2 * (energy w - pairs w) =
      (w row - w column) ^ 2 + (w column - w difference) ^ 2 +
        (w difference - w row) ^ 2 := by unfold energy pairs; ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left (by norm_num : (2 : ℚ) ≠ 0), h,
    add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]
  exact ⟨And.left, fun h => ⟨h, (h.1.trans h.2).symm⟩⟩

/-- Outside uniform weights, the readings identify precisely the two classes. -/
theorem same_gap_iff (w : Colour → ℚ) (i j : Edge 2) (hw : triple w ≠ 0) :
    gap (double wiring i) H w = gap (double wiring j) H w ↔
      (original i = column ↔ original j = column) ∨
        (w row = w column ∧ w column = w difference) := by
  rw [double_eq, double_eq, mul_right_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hw)),
    ← energy_eq]
  by_cases hi : original i = column <;> by_cases hj : original j = column <;>
    simp [hi, hj, eq_comm]

#print axioms no_point
#print axioms incident
#print axioms triangle
#print axioms perm_complete
#print axioms perm_surjective
#print axioms perm_bijective
#print axioms coeff_perm
#print axioms pattern_zero
#print axioms candidates
#print axioms excluded
#print axioms rigidity
#print axioms original_coeff
#print axioms coeff_eq
#print axioms sum_coeff
#print axioms ones
#print axioms original_count
#print axioms excess_eq
#print axioms gap_eq
#print axioms double_eq
#print axioms double_zero
#print axioms any_edge
#print axioms column_edge
#print axioms noncolumn_edge
#print axioms universal_iff
#print axioms positions
#print axioms obstruction
#print axioms same_gap_iff

end FixedEdgeChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.MixtureRecovery

/-! Checks on actual normalized gaps, including signed and zero-total weights. -/

open TDCSG.Physics TDCSG.Physics.Tetrahedron.Colour TDCSG.Physics.DoublingTensor
open TDCSG.Physics.TorsionGraph TDCSG.Physics.TorsionSigned TDCSG.Physics.FixedEdge
open TDCSG.Physics.MixtureRecovery

namespace MixtureRecoveryChecks

private def weights (a b c : ℚ) : Tetrahedron.Colour → ℚ
  | row => a
  | column => b
  | difference => c

variable (H : Type*) [Fintype H] [Nonempty H]

/-- Both nonzero readings at zero total, with a nontrivial replica type. -/
theorem zero_total :
    readings (Fin 3) (weights 1 1 (-2)) = (0, -790272, 38723328) := by
  rw [readings_eq]
  norm_num [weights, total, energy, triple]

/-- Nonzero total and a base gap do not rescue a vanishing row repetition. -/
theorem base_row_ambiguity :
    let w := weights 2 2 (-1)
    let z := weights (-2) (-2) 1
    gap wiring H w = gap wiring H z ∧
      gap (double wiring rowEdge) H w = gap (double wiring rowEdge) H z ∧
      ¬ SameWeights w z := by
  simp [gap_eq, double_eq, original_row, sameWeights_iff]
  norm_num [weights, total, triple, pairs]

/-- The column and joint repetitions can tie when the totals differ. -/
theorem column_joint_ambiguity :
    let w := weights 1 2 3
    let z := weights (-1) (-2) 3
    gap (double wiring columnEdge) H w = gap (double wiring columnEdge) H z ∧
      gap jointWiring H w = gap jointWiring H z ∧
      ¬ SameWeights w z := by
  simp [joint_gap, double_eq, original_column, sameWeights_iff]
  norm_num [weights, total, triple, energy]

/-- The base and joint readings can tie when the energies differ. -/
theorem base_joint_ambiguity :
    let w := weights 1 6 6
    let z := weights 2 2 9
    gap wiring H w = gap wiring H z ∧ gap jointWiring H w = gap jointWiring H z ∧
      ¬ SameWeights w z := by
  simp [gap_eq, joint_gap, sameWeights_iff]
  norm_num [weights, total, triple, energy]

/-- A candidate with a missing colour cannot match the calibrated three gaps. -/
theorem excludes_missing (w z : Tetrahedron.Colour → ℚ)
    (hw : triple w ≠ 0) (hz : triple z = 0) : readings H w ≠ readings H z := by
  intro h
  have he := (sameWeights_iff w z).mp ((readings_iff w z H hw).mp h)
  exact hw (he.2.2.trans hz)

/-- At zero total the new pair needs only the column and joint readings. -/
theorem zero_total_two (w z : Tetrahedron.Colour → ℚ) (hw : triple w ≠ 0)
    (hsw : total w = 0) (hsz : total z = 0)
    (hc : gap (double wiring columnEdge) H w = gap (double wiring columnEdge) H z)
    (hj : gap jointWiring H w = gap jointWiring H z) : SameWeights w z := by
  apply (readings_iff w z H hw).mp
  unfold readings
  simp [gap_eq, hsw, hsz, hc, hj]

/-- At nonzero total the original three gaps already identify the weights. -/
theorem nonzero_total (w z : Tetrahedron.Colour → ℚ) (hw : triple w ≠ 0)
    (hz : triple z ≠ 0) (hs : total w ≠ 0)
    (h : gap wiring H w = gap wiring H z ∧
      ∀ j, gap (double wiring j) H w = gap (double wiring j) H z) :
    SameWeights w z := by
  have hh := ((singleReadings_iff w z H hw hz).mp ((all_single_eq_iff w z H).mp h))
  simpa [hs] using hh

#print axioms energy_add_pairs
#print axioms energy_pos
#print axioms invariants_perm
#print axioms sameWeights_iff
#print axioms original_row
#print axioms original_column
#print axioms original_difference
#print axioms singleReadings_eq
#print axioms singleReadings_iff
#print axioms all_single_eq_iff
#print axioms repeat_gap
#print axioms jointWiring_eq
#print axioms joint_gap
#print axioms readings_eq
#print axioms readings_iff
#print axioms zero_total
#print axioms base_row_ambiguity
#print axioms column_joint_ambiguity
#print axioms base_joint_ambiguity
#print axioms excludes_missing
#print axioms zero_total_two
#print axioms nonzero_total

end MixtureRecoveryChecks

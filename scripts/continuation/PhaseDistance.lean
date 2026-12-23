/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation

/-!
# Downstream checks for equality at the base-512 sample distance
-/

open Polynomial Finset
open TDCSG.Continuation.Mahler.Poles.Stride.Phase
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512.PhaseDistance

namespace PhaseDistanceChecks

/-- Five survivors in each phase class, spread over all six rows. -/
def tenModes : Finset ℕ := {1, 2, 4, 5, 7, 8, 28, 29, 31, 32}

example : tenModes.card = 10 ∧ tenModes ⊆ times := by decide

example : ∀ s ∈ starts, ∃ j : Fin 4, s + 9 * j.val ∉ tenModes := by decide

/-- The specified five-plus-five pattern recovers even though every row is incomplete. -/
theorem ten_modes_recover {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (h : ∀ t ∈ tenModes, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) :
    totals 512 (mapped p) = totals 512 (mapped q) :=
  (totals_at_cap_iff hp hq).mpr
    (recover_of_ten_mixed (by decide) (by decide) ⟨1, by decide, by decide⟩
      ⟨2, by decide, by decide⟩ hp hq h)

/-- The corresponding balanced twelve-survivor pattern still has no full row. -/
def twelveModes : Finset ℕ := insert 34 (insert 35 tenModes)

example : twelveModes.card = 12 ∧ twelveModes ⊆ times := by decide

example : ∀ s ∈ starts, ∃ j : Fin 4, s + 9 * j.val ∉ twelveModes := by decide

/-- The specified six-plus-six survivor pattern admits no collision of totals. -/
theorem balanced_modes_recover {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (h : ∀ t ∈ twelveModes, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) :
    totals 512 (mapped p) = totals 512 (mapped q) :=
  ten_modes_recover hp hq (fun t ht ↦ h t (by simp [twelveModes, ht]))

/-- The whole second class admits a collision of distinct totals. -/
theorem second_class_ambiguous :
    ∃ p q : E[X], Valid 8 p ∧ Valid 8 q ∧
      totals 512 (mapped p) ≠ totals 512 (mapped q) ∧
      ∀ t ∈ phaseClass 2, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ) :=
  (twelve_survivors_ambiguous_iff (by decide) (by decide)).mpr ⟨2, by decide, rfl⟩

/-- Equality in the distance lower bound forces an explicitly specified polynomial difference. -/
theorem equality_pencils {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (h : sampleDistance p q = 12) :
    (∃ c : E, c ≠ 0 ∧ p - q = C c * pencil 1) ∨
    (∃ c : E, c ≠ 0 ∧ p - q = C c * pencil 2) := by
  obtain ⟨s, hs, c, hc, he⟩ := (sample_distance_eq_twelve_iff hp hq).mp h
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact Or.inl ⟨c, hc, he⟩
  · exact Or.inr ⟨c, hc, he⟩

#print axioms frequency_rounding_error
#print axioms roundedPower_error
#print axioms exists_four_good_edges
#print axioms determinant_coordinate_bound
#print axioms exact_determinant_bound
#print axioms exactMatrix_coeff_bound
#print axioms nonperiodic_coeff_bound
#print axioms ten_mixed_complex_collision
#print axioms recover_of_ten_mixed
#print axioms twelve_survivors_ambiguous_iff
#print axioms sample_distance_eq_twelve_iff
#print axioms ten_modes_recover
#print axioms balanced_modes_recover
#print axioms second_class_ambiguous
#print axioms equality_pencils

end PhaseDistanceChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.SampleDistanceCertified

/-!
# Downstream checks for individual Mahler samples
-/

open Polynomial Finset
open TDCSG.Continuation.Mahler.Poles.Stride.Phase
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

namespace SampleDistanceChecks

/-- Agreement along the fixed start-five row forces the second phase class pencil. -/
theorem start_five {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (h : ∀ j : Fin 4, sample 512 (mapped p) (5 + 9 * (j : ℕ)) =
      sample 512 (mapped q) (5 + 9 * (j : ℕ))) (hne : p ≠ q) :
    ∃ c : E, c ≠ 0 ∧ p - q = C c * pencil 5 ∧ sampleDistance p q = 12 := by
  obtain ⟨c, hc, hd⟩ := whole_row_dichotomy hp hq (s := 5) (by decide) h
  have hn : c ≠ 0 := by
    intro hzero
    exact hne (sub_eq_zero.mp (by simpa [hzero] using hc))
  exact ⟨c, hn, hc, by simpa [hn] using hd⟩

/-- Keeping all modes in one stride-three class leaves a cap-eight ambiguity. -/
theorem class_erasure :
    ∃ T ⊆ times, T.card = 12 ∧ ∃ p : E[X], Valid 8 p ∧
      totals 512 (mapped p) ≠ totals 512 (mapped (0 : E[X])) ∧
      ∀ t ∈ T, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped (0 : E[X])) (t : ℤ) := by
  let T := times.filter fun t ↦ t % 3 = 1
  have hp := valid_pencil (1 : E) 1
  have hz : Valid 8 (0 : E[X]) := by simp [Valid]
  refine ⟨T, filter_subset _ _, by decide, C 1 * pencil 1, hp, ?_, ?_⟩
  · rw [ne_eq, totals_at_cap_iff hp hz]
    intro h
    have hd := pencil_distance (s := 1) (c := 1) (by decide) (by simp)
    rw [h] at hd
    simp [sampleDistance] at hd
  · intro t ht
    have hc := (Finset.mem_filter.mp ht).2
    have he := (pencil_zero_iff (c := (1 : E)) (s := 1) (t := t) (by simp)).mpr hc
    simpa [sample] using he

/-- The pencil agrees at mode 34 and disagrees at the adjacent mode 35. -/
theorem replace_one_survivor :
    sample 512 (mapped (C (1 : E) * pencil 1)) 34 = 0 ∧
    sample 512 (mapped (C (1 : E) * pencil 1)) 35 ≠ 0 := by
  refine ⟨(pencil_zero_iff (by simp : (1 : E) ≠ 0)).mpr (by decide), ?_⟩
  exact (pencil_zero_iff (by simp : (1 : E) ≠ 0)).not.mpr (by decide)

/-- The start-one row and a late sample from the start-two row suffice. -/
theorem five_survivors {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (hrow : ∀ j : Fin 4, sample 512 (mapped p) (1 + 9 * (j : ℕ)) =
      sample 512 (mapped q) (1 + 9 * (j : ℕ)))
    (h29 : sample 512 (mapped p) 29 = sample 512 (mapped q) 29) :
    totals 512 (mapped p) = totals 512 (mapped q) :=
  recover_of_row_and_opposite_sample hp hq (s := 1) (t := 29) (by decide) (by decide) hrow h29

#print axioms totals_at_cap_iff
#print axioms whole_row_dichotomy
#print axioms pencil_distance
#print axioms sample_distance_ge_six
#print axioms whole_row_of_seven
#print axioms rounded_determinant_bound
#print axioms certificate_of_rounded_bounds
#print axioms differenceCertificate_of_node_error
#print axioms sample_distance_least_of_node_error
#print axioms recover_of_node_error
#print axioms five_survivors
#print axioms start_five
#print axioms class_erasure
#print axioms replace_one_survivor

end SampleDistanceChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation

/-!
# Sharp corruption and erasure checks for the six base-512 progressions
-/

open Polynomial
open TDCSG.Continuation.Mahler.Poles.Stride
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

namespace MahlerDistance

/-- Each of the six rows contains four samples at both caps. -/
theorem samples_per_row (s : Row) (hs : s ∈ menu) :
    phasePeriod 9 s.2 * (7 - 7 / 2) = 4 ∧ phasePeriod 9 s.2 * (8 - 8 / 2) = 4 := by
  have h : ∀ t ∈ menu, (t : Row).2 = 9 := by decide
  rw [h s hs]
  decide

/-- Two arbitrary row replacements at degree seven still determine the total vector. -/
theorem recover_seven {p q : E[X]} {y : Record 2 9 7}
    (hp : Valid 7 p) (hq : Valid 7 q)
    (hp' : rowDistance menu (record 2 9 7 (mapped p)) y ≤ 2)
    (hq' : rowDistance menu (record 2 9 7 (mapped q)) y ≤ 2) :
    totals 512 (mapped p) = totals 512 (mapped q) := by
  exact (corruption_iff (e := 2) (by decide) (by decide) (by decide) good_menu).mp
    (by rw [distances.1]; decide) p q y hp hq hp' hq'

/-- At degree eight one arbitrary row replacement is still correctable. -/
theorem recover_eight {p q : E[X]} {y : Record 2 9 8}
    (hp : Valid 8 p) (hq : Valid 8 q)
    (hp' : rowDistance menu (record 2 9 8 (mapped p)) y ≤ 1)
    (hq' : rowDistance menu (record 2 9 8 (mapped q)) y ≤ 1) :
    totals 512 (mapped p) = totals 512 (mapped q) := by
  exact (corruption_iff (e := 1) (by decide) (by decide) (by decide) good_menu).mp
    (by rw [distances.2]; decide) p q y hp hq hp' hq'

/-- At degree eight the three differences can be split one versus two in one received record. -/
theorem ambiguous_eight :
    ∃ (p : E[X]) (y : Record 2 9 8), Valid 8 p ∧ (∀ n, IsIntegral ℤ (p.coeff n)) ∧
      totals 512 (mapped p) ≠ totals 512 0 ∧
      rowDistance menu (record 2 9 8 (mapped p)) y ≤ 1 ∧
      rowDistance menu (record 2 9 8 0) y ≤ 2 := by
  exact exists_ambiguous_of_distance_le (by decide) (by decide) (by decide) good_menu
    (by rw [distances.2])

/-- Losing the second class leaves a record shared by zero and an input with different totals. -/
theorem lose_class :
    ∃ p : E[X], Valid 8 p ∧ totals 512 (mapped p) ≠ totals 512 0 ∧
      rowDistance (menu \ second) (record 2 9 8 (mapped p)) (record 2 9 8 0) = 0 := by
  have h : menu \ second = first := by decide
  obtain ⟨p, hp, _, hn, he⟩ :=
    exists_agreement_of_blind (by decide) (by decide) erasure_control.2.2.2.2.1
  exact ⟨p, hp, hn, by rw [h]; exact (rowDistance_eq_zero_iff _ _).mpr he⟩

/-- At the same loss count, keeping the mixed triple suffices at degree eight. -/
theorem keep_mixed {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (he : rowDistance mixed (record 2 9 8 (mapped p)) (record 2 9 8 (mapped q)) = 0) :
    totals 512 (mapped p) = totals 512 (mapped q) := by
  exact (erasure_iff (by decide) (by decide) fun s hs ↦ good_menu s
    (erasure_control.2.1 hs)).mp erasure_control.2.2.2.2.2 p q hp hq he

/-- The two erasure patterns have the same cost in rows. -/
theorem equal_losses : (menu \ first).card = 3 ∧ (menu \ mixed).card = 3 := by decide

#print axioms record_eq_of_totals_eq
#print axioms exists_agreement_of_blind
#print axioms distance_le
#print axioms exists_at_distance
#print axioms erasure_iff
#print axioms erasure_budget_iff
#print axioms exists_received_iff
#print axioms exists_ambiguous_of_distance_le
#print axioms corruption_iff
#print axioms distances
#print axioms erasure_control
#print axioms samples_per_row
#print axioms recover_seven
#print axioms recover_eight
#print axioms ambiguous_eight
#print axioms lose_class
#print axioms keep_mixed
#print axioms equal_losses

end MahlerDistance

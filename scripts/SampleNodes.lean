/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation

/-!
# Downstream checks for sample node enclosures and erasure recovery
-/

open Polynomial
open TDCSG.Continuation.Mahler.Poles.Stride.Phase
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

namespace SampleNodesChecks

/-- The determinant certificate uses the actual four analytic frequencies. -/
theorem exact_nodes_certified : DifferenceCertificate :=
  difference_certificate

/-- Distinct admissible totals have distance at least twelve, with equality attained. -/
theorem exact_minimum :
    (∀ p q : E[X], Valid 8 p → Valid 8 q → totals 512 (mapped p) ≠ totals 512 (mapped q) →
      12 ≤ sampleDistance p q) ∧
      ∃ p q : E[X], Valid 8 p ∧ Valid 8 q ∧
        totals 512 (mapped p) ≠ totals 512 (mapped q) ∧ sampleDistance p q = 12 :=
  sample_distance_least

/-- The twelve modes in the first phase class. -/
def firstClass : Finset ℕ := times.filter fun t ↦ t % 3 = 1

/-- The first phase class with one late mode from the second phase class. -/
def thirteenModes : Finset ℕ := insert 35 firstClass

/-- Twelve specified readings can agree for distinct totals at distance twelve. -/
theorem twelve_survivors_ambiguous :
    firstClass ⊆ times ∧ firstClass.card = 12 ∧
      ∃ p : E[X], Valid 8 p ∧
        totals 512 (mapped p) ≠ totals 512 (mapped (0 : E[X])) ∧
        sampleDistance p 0 = 12 ∧ ∀ t ∈ firstClass, sample 512 (mapped p) (t : ℤ) = 0 := by
  have hp := valid_pencil (1 : E) 1
  have hq : Valid 8 (0 : E[X]) := by simp [Valid]
  have hd := pencil_distance (s := 1) (c := (1 : E)) (by decide) (by simp)
  refine ⟨by decide, by decide, C 1 * pencil 1, hp, ?_, hd, ?_⟩
  · rw [ne_eq, totals_at_cap_iff hp hq]
    intro h
    rw [h] at hd
    simp [sampleDistance] at hd
  · intro t ht
    exact (pencil_zero_iff (c := (1 : E)) (s := 1) (by simp)).mpr
      (Finset.mem_filter.mp ht).2

/-- Agreement on those thirteen specified modes forces equality at the degree cap. -/
theorem thirteen_survivors_recover {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (h : ∀ t ∈ thirteenModes, sample 512 (mapped p) (t : ℤ) =
      sample 512 (mapped q) (t : ℤ)) : p = q :=
  (totals_at_cap_iff hp hq).mp (recover_of_thirteen hp hq (by decide) (by decide) h)

#print axioms oddNodes_rounding_error
#print axioms difference_certificate
#print axioms sample_distance_least
#print axioms recover_of_thirteen
#print axioms exact_nodes_certified
#print axioms exact_minimum
#print axioms twelve_survivors_ambiguous
#print axioms thirteen_survivors_recover

end SampleNodesChecks

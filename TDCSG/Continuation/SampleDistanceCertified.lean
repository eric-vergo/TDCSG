/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleDistanceCertificate
public import TDCSG.Continuation.SampleDistancePerturbation

/-!
# The cap-eight sample distance from four node enclosures
-/

@[expose] public section

open Polynomial

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-- The flat sample index set is exactly the four readings in each original row. -/
theorem times_eq_menu_modes :
    times = menu.biUnion fun s ↦ (Finset.range (phasePeriod 9 s.2 * (8 - 8 / 2))).image
      fun j ↦ s.1 + s.2 * j := by decide

/-- The four complex node enclosures suffice for the seven-zero certificate. -/
theorem differenceCertificate_of_node_error
    (he : ∀ j, ‖oddNodes j - roundedNode j‖ ≤ 1 / 10000) : DifferenceCertificate :=
  certificate_of_rounded_bounds norm_roundedNode_le_one he
    (fun _ hS _ ↦ rounded_determinant_bound hS)

/-- A complete row and one sample from the opposite phase class determine the totals. -/
theorem recover_of_row_and_opposite_sample {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    {s t : ℕ} (hs : s ∈ starts) (ht : t % 3 ≠ s % 3)
    (hrow : ∀ j : Fin 4, sample 512 (mapped p) (s + 9 * (j : ℕ)) =
      sample 512 (mapped q) (s + 9 * (j : ℕ)))
    (htie : sample 512 (mapped p) t = sample 512 (mapped q) t) :
    totals 512 (mapped p) = totals 512 (mapped q) := by
  obtain ⟨c, hpoly, _⟩ := whole_row_dichotomy hp hq hs hrow
  have hc : c = 0 := by
    by_contra hn
    have hz := (difference_eq_zero_iff p q t).mpr htie
    rw [hpoly] at hz
    exact ht ((pencil_zero_iff hn).mp hz)
  rw [totals_at_cap_iff hp hq]
  exact sub_eq_zero.mp (by simpa [hc] using hpoly)

/-- Thirteen known surviving readings determine the totals under the four node enclosures. -/
theorem recover_of_node_error
    (he : ∀ j, ‖oddNodes j - roundedNode j‖ ≤ 1 / 10000)
    {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) {T : Finset ℕ} (hT : T ⊆ times)
    (hc : 13 ≤ T.card)
    (hagree : ∀ t ∈ T, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) :
    totals 512 (mapped p) = totals 512 (mapped q) :=
  recover_of_thirteen_survivors (differenceCertificate_of_node_error he) hp hq hT hc hagree

/-- Under the four node enclosures, twelve is the sharp distance for distinct chain totals. -/
theorem sample_distance_least_of_node_error
    (he : ∀ j, ‖oddNodes j - roundedNode j‖ ≤ 1 / 10000) :
    (∀ p q : E[X], Valid 8 p → Valid 8 q → totals 512 (mapped p) ≠ totals 512 (mapped q) →
      12 ≤ sampleDistance p q) ∧
      ∃ p q : E[X], Valid 8 p ∧ Valid 8 q ∧
        totals 512 (mapped p) ≠ totals 512 (mapped q) ∧ sampleDistance p q = 12 := by
  constructor
  · intro p q hp hq htotal
    exact sample_distance_least_of_certificate (differenceCertificate_of_node_error he) hp hq
      (fun h ↦ htotal (h ▸ rfl))
  · have hp := valid_pencil (1 : E) 1
    have hq : Valid 8 (0 : E[X]) := by simp [Valid]
    have hd := pencil_distance (s := 1) (c := 1) (by decide) (by simp)
    refine ⟨Polynomial.C 1 * pencil 1, 0, hp, hq, ?_, hd⟩
    rw [ne_eq, totals_at_cap_iff hp hq]
    intro hn
    rw [hn] at hd
    simp [sampleDistance] at hd

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

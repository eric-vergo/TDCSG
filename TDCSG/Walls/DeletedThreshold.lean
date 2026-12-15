/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.DeletedPulseBounds
public import TDCSG.Walls.DeletedPulseSharp
public import TDCSG.Walls.DeletedThresholdCheck

/-!
# Exact radius-two duration with one unlocated lost tick

The four-cost certificate controls every longer horizon by extending the surviving
record eight ticks at a time. Both candidate loss positions remain independent.
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open EdgeCrossover (AdmissibleWidth pulse)
open PulseDuration (common_record_iff count count_sum errors)

namespace Threshold

private theorem shift_pulse (s n w a : ℕ) :
    shift s (pulse n w a) = pulse n w (s + a) := by
  funext i
  simp [shift, pulse, add_comm, add_left_comm]

private theorem cost_lower {n m u v : ℕ} (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ 8)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) (a b k : ℕ) :
    (potential (pulse n u a) (pulse m v b)).map (· + 2 * k) ≤
      costs (pulse n u a) (pulse m v b) (8 * k + 44) := by
  induction k generalizing a b with
  | zero => simpa [Costs.map] using potential_le (pulse n u a) (pulse m v b)
  | succ k ih =>
    have hi := ih (8 + a) (8 + b)
    rw [← shift_pulse 8 n u a, ← shift_pulse 8 m v b] at hi
    have hs := prepend_mono (pulse n u a) (pulse m v b) 8 hi
    rw [prepend_map_add] at hs
    have h := Costs.le_trans (Costs.map_add_le (pulse_certificate hn hnm hm hu hv a b).2 (2 * k)) hs
    have hadd (p : Costs) : (p.map (· + 2)).map (· + 2 * k) = p.map (· + 2 * (k + 1)) := by
      cases p
      simp [Costs.map, Nat.mul_succ, add_comm, add_assoc]
    rw [hadd] at h
    rw [show 8 * (k + 1) + 44 = 8 + (8 * k + 44) by omega, costs, prepend_add]
    exact h

end Threshold

/-- Every choice of both original loss indices leaves at least two disagreements per
substitution plus one at the linear threshold for budgets from four onward. -/
theorem eight_distance_lower {n m u v t : ℕ} (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ 8)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) (ht : 4 ≤ t) (a b d e : ℕ) :
    2 * t < errors (8 * t + 12) (dropTick d (pulse n u a)) (dropTick e (pulse m v b)) := by
  have hp := (Threshold.pulse_certificate hn hnm hm hu hv a b).1
  have hc := (Threshold.cost_lower hn hnm hm hu hv a b (t - 4)).2.2.2
  have he := Threshold.costs_le_errors (pulse n u a) (pulse m v b) (8 * (t - 4) + 44) d e
  have h := hc.trans he
  change (Threshold.potential (pulse n u a) (pulse m v b)).neither + 2 * (t - 4) ≤ _ at h
  rw [show 8 * (t - 4) + 44 = 8 * t + 12 by omega] at h
  omega

/-- The sharp linear nominal duration for all budgets from four onward. -/
theorem eight_tail_iff {t L : ℕ} (ht : 4 ≤ t) :
    Identifies 8 t L ↔ 8 * t + 13 ≤ L := by
  refine ⟨necessary le_rfl, fun h ↦ Identifies.mono ⟨by omega, ?_⟩ h⟩
  intro n m u v a b d e hn hnm hm hu hv _ _ z hx hy
  exact (eight_distance_lower hn hnm hm hu hv ht a b d e).not_ge
    (common_record_iff.mp ⟨z, hx, hy⟩)

/-- Exact nominal duration at cutoff eight, including the small budgets. -/
def eightDuration (t : ℕ) : ℕ := if t ≤ 3 then eight t else 8 * t + 13

/-- The duration includes the lost tick. Each explanation may lose a different tick. -/
theorem eight_threshold_iff {t L : ℕ} : Identifies 8 t L ↔ eightDuration t ≤ L := by
  by_cases ht : t ≤ 3
  · simpa [eightDuration, ht] using eight_iff (L := L) ht
  · simpa [eightDuration, ht] using eight_tail_iff (L := L) (by omega : 4 ≤ t)

private theorem four_eight_disagrees (i : ℕ) :
    dropTick 4 (pulse 4 1 0) i ≠ dropTick 7 (pulse 8 2 1) i ↔
      11 ≤ i ∧ (i % 8 = 3 ∨ i % 8 = 6) := by
  by_cases hi : i < 11
  · interval_cases i <;> decide +kernel
  rw [Ne, Bool.eq_iff_iff]
  simp only [dropTick, Function.comp_apply, pulse, tick, Nat.add_zero,
    show ¬ i < 4 by omega, show ¬ i < 7 by omega, ite_false]
  simp only [decide_eq_true_eq]
  omega

/-- Mismatches of the sharp tail witness on the shared surviving indices.
The original loss indices are four and seven, respectively. -/
theorem four_eight_survivor_changes (L : ℕ) :
    IndexedPulse.changes L (dropTick 4 (pulse 4 1 0)) (dropTick 7 (pulse 8 2 1)) =
      {i ∈ Finset.range L | 11 ≤ i ∧ (i % 8 = 3 ∨ i % 8 = 6)} := by
  ext i
  simp only [IndexedPulse.changes, Finset.mem_filter, four_eight_disagrees]

/-- At the sharp nominal duration the tail witness gains exactly one mismatch
from its last surviving tick. -/
theorem four_eight_at_threshold (t : ℕ) :
    errors (8 * t + 12) (dropTick 4 (pulse 4 1 0)) (dropTick 7 (pulse 8 2 1)) = 2 * t + 1 := by
  rw [show 8 * t + 12 = (8 * t + 11) + 1 by omega]
  change count _ _ = _
  rw [count_sum, Finset.sum_range_succ, ← count_sum]
  change errors (8 * t + 11) _ _ + _ = _
  rw [four_eight, ite_eq_left ((four_eight_disagrees (8 * t + 11)).mpr (by omega))]

/-- The tail witness occurs on strict radius-two disk orbits. Its loss indices
are original ticks, so the clockwise turn still occurs at each lost reading. -/
theorem four_eight_disk_disagrees :
    ∃ (P : MarkedMean.Placement 4 2 1) (Q : MarkedMean.Placement 8 2 2), ∀ i : ℕ,
      (¬ (((genA 4 2)^[tick 4 i] (P.site 0) ∈ rightDisk 2) ↔
          ((genA 8 2)^[tick 7 i] (Q.site 1) ∈ rightDisk 2))) ↔
        11 ≤ i ∧ (i % 8 = 3 ∨ i % 8 = 6) := by
  obtain ⟨P⟩ := MarkedMean.two_placement (N := 4) (k := 1) (by decide) (by decide) (by decide)
  obtain ⟨Q⟩ := MarkedMean.two_placement (N := 8) (k := 2) (by decide) (by decide) (by decide)
  refine ⟨P, Q, fun i ↦ ?_⟩
  have hp := placement P 0 4 i
  have hq := placement Q 1 7 i
  simp only [Nat.cast_zero] at hp
  simp only [Nat.cast_one] at hq
  rw [← hp, ← hq, ← Bool.eq_iff_iff]
  exact four_eight_disagrees i

end TDCSG.Walls.DeletedPulse

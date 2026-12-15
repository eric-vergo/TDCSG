/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Walls.IndexedPulseSwitch
public import TDCSG.Walls.IndexedPulseResonance

/-!
# Extremal pulse pairs with their original tick registration
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset PulseDuration EdgeCrossover PulseCutoff

variable {K t L n m u v r P : ℕ} {s : List ℕ}


/-- At the first sufficient length a worst pair disagrees exactly `2t+1` times,
including the last tick. Dropping it gives a longest ambiguous prefix. The phase
shift `a` converts the cyclic list into the original indices for both masks. -/
theorem extremal (hK : 4 ≤ K) (t : ℕ) :
    ∃ n m u v r j, 3 ≤ n ∧ n < m ∧ m ≤ K ∧ AdmissibleWidth n u ∧ AdmissibleWidth m v ∧
      r < n.gcd m ∧ j < (row n m u v r).length ∧
      let p := pos (row n m u v r) (n.lcm m)
      let a := p j + 1
      let D := changes (duration K t) (pulse n u a) (pulse m v (a + r))
      duration K t - 1 ∈ D ∧ D.card = 2 * t + 1 ∧
      ∀ i, i ∈ D ↔ ∃ l < 2 * t + 1, a + i = p (j + 1 + l) := by
  have hr : (rows K).toFinset.Nonempty :=
    ⟨_, List.mem_toFinset.mpr (mem_rows.mpr ⟨3, 4, 1, 1, 0, by decide, by decide, hK,
      by unfold AdmissibleWidth; decide, by unfold AdmissibleWidth; decide, by decide, rfl, rfl⟩)⟩
  obtain ⟨⟨P, s⟩, hs, he⟩ := exists_mem_eq_sup _ hr
    (fun p ↦ gap p.2 p.1 (2 * t + 1))
  change duration K t = gap s P (2 * t + 1) at he
  have hs' := List.mem_toFinset.mp hs
  have hd := (row_bounds hs').1
  obtain ⟨j, hj, he'⟩ := exists_mem_eq_sup _ (nonempty_range_iff.mpr hd.ne')
    (fun j ↦ pos s P (j + (2 * t + 1)) - pos s P j)
  have e := he.trans he'
  obtain ⟨n, m, u, v, r, hn, hnm, hm, hu, hv, hr, rfl, rfl⟩ := mem_rows.mp hs'
  refine ⟨n, m, u, v, r, j, hn, hnm, hm, hu, hv, hr, mem_range.mp hj, ?_⟩
  rw [e]
  simpa only [changes, mem_filter, mem_range, count, row, bne_iff_ne, pulse, add_zero, zero_add,
    Nat.succ_eq_add_one, add_assoc, add_comm, add_left_comm] using
    window (row_periodic n m u v r) hd j (Nat.succ_pos (2 * t))

/-- Mismatch sets for the first three budgets at cutoff eight. -/
theorem seven_eight_changes (ht : t < 3) :
    changes (eight t) (pulse 7 2 2) (pulse 8 2 (if t = 2 then 4 else 3)) =
      if t = 0 then {12} else if t = 1 then {12, 14, 19} else {4, 6, 19, 21, 26} := by
  interval_cases t <;> decide +kernel

/-- The order-four versus order-eight obstruction uses the last two ticks in each block. -/
theorem four_eight_changes (L : ℕ) : changes L (pulse 4 2 2) (pulse 8 2 6) =
    {i ∈ range L | i % 8 = 6 ∨ i % 8 = 7} := by
  ext i
  simp only [changes, mem_filter]
  apply and_congr_right'
  rw [Ne, Bool.eq_iff_iff]
  simp only [pulse, decide_eq_true_eq]
  omega

end TDCSG.Walls.IndexedPulse

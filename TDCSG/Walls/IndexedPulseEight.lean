/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.IndexedPulseCutoff

/-!
# Sharp duration for every substitution budget at cutoff eight
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open PulseDuration EdgeCrossover PulseCutoff

/-- The first three budgets use the seven/eight pair. -/
def eight (t : ℕ) : ℕ := if t < 3 then 13 + 7 * t else 8 * t + 7

private def test (n m u v r : ℕ) : Bool :=
  let P := n.lcm m
  let s := row n m u v r
  let d := s.length
  0 < d && P ≤ 4 * d && ((List.range (3 + d)).all fun t ↦
    decide (gap s P (2 * t + 1) ≤ eight t))

private def scans (K : ℕ) : Bool :=
  (List.range (K + 1)).all fun m ↦ (List.range m).all fun n ↦
    n < 3 || (List.range (n + 1)).all fun u ↦
      u < n / 3 || (n + 1) / 2 < u || (List.range (m + 1)).all fun v ↦
        v < m / 3 || (m + 1) / 2 < v || (List.range (n.gcd m)).all fun r ↦ test n m u v r

set_option maxHeartbeats 900000 in
-- The kernel reduces every relative phase and all required budget residues.

private theorem eight_checked : scans 8 = true := by decide +kernel

variable {n m u v r t L : ℕ}

private theorem test_spec (ht : test n m u v r = true) (t : ℕ) :
    Valid (row n m u v r) (n.lcm m) (2 * t + 1) (eight t) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨⟨hd, hp⟩, hg⟩ := ht
  by_cases h : t < 3
  · exact ⟨hd, hg _ (by omega)⟩
  rw [eight, ite_eq_right h]
  refine tail_iff.mpr ⟨hd, hp, fun r hr ↦ ⟨hd, ?_⟩⟩ t (le_of_not_gt h)
  simpa [eight] using hg (3 + r) (by omega)

private theorem all_phases (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ 8)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) (a b t : ℕ) :
    2 * t < errors (eight t) (pulse n u a) (pulse m v b) := by
  apply (phases_iff (by omega) (by omega)).mp _ a b
  intro r hr
  apply test_spec
  have h := eight_checked
  simp only [scans, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hu, hu'⟩ := hu
  obtain ⟨hv, hv'⟩ := hv
  exact ((((h m (by omega) n hnm).resolve_left (by omega)) u (by omega)).resolve_left
    (by omega) v (by omega)).resolve_left (by omega) r hr

private theorem short_witness (ht : t < 3) :
    errors (12 + 7 * t) (pulse 7 2 2) (pulse 8 2 (if t = 2 then 4 else 3)) ≤ 2 * t := by
  have h : ∀ t : Fin 3, errors (12 + 7 * t.val) (pulse 7 2 2)
      (pulse 8 2 (if t.val = 2 then 4 else 3)) ≤ 2 * t.val := by decide
  exact h ⟨t, ht⟩

/-- The joint cutoff for orders three through eight, including all widths and phases. -/
theorem eight_iff : EdgeCrossover.Identifies 8 t L ↔ eight t ≤ L := by
  constructor
  · intro h
    unfold eight
    split
    · rename_i ht
      by_contra! hl
      have hd := (errors_mono (by omega : L ≤ 12 + 7 * t) _ _).trans (short_witness ht)
      obtain ⟨z, hx, hy⟩ := common_record_iff.mpr hd
      exact h (by decide : 3 ≤ 7) (by decide : 7 < 8) le_rfl
        (by unfold AdmissibleWidth; decide) (by unfold AdmissibleWidth; decide) z hx hy
    exact four_eight_obstruction le_rfl h
  intro h n m u v a b hn hg hm hu hv z hx hy
  have hl := (all_phases hn hg hm hu hv a b t).trans_le (errors_mono h _ _)
  exact hl.not_ge (common_record_iff.mp ⟨z, hx, hy⟩)

/-- The proposed expression specializes to the exact threshold at eight. -/
theorem proposed_eight (t : ℕ) : proposed 8 t = eight t := by
  by_cases ht : t < 4
  · have h : ∀ i : Fin 4, proposed 8 i = eight i := by decide +kernel
    exact h ⟨t, ht⟩
  let q := (4 * t + 1).sqrt
  have hl : q * q ≤ 4 * t + 1 := Nat.sqrt_le _
  have hh : 4 * t + 1 < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
  rw [Nat.mul_succ, Nat.succ_mul q q] at hh
  have hq : 4 ≤ q := Nat.le_sqrt.mpr (by omega)
  have hq' : q ≤ t := by
    have := Nat.mul_le_mul_right q hq
    omega
  rw [eight, ite_eq_right (by omega : ¬ t < 3), proposed, max_eq_left]
  unfold adjacent
  dsimp only
  change (if 2 * (t - q * q / 4) < (q + 1) / 2 then _ else _) ≤ _
  unfold q at *
  split_ifs <;> omega

end TDCSG.Walls.IndexedPulse

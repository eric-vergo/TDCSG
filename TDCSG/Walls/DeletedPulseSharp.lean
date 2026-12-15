/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeletedPulseTest

/-!
# Sharp one-loss thresholds through order eight
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open PulseDuration EdgeCrossover

variable {K t L : ℕ}

/-- Nominal length with no substitutions at cutoffs four through eight. -/
def clean (K : ℕ) := if K ≤ 5 then 3 * K - 1 else 3 * K - 3

/-- Nominal length at cutoff eight for budgets zero through three. -/
def eight (t : ℕ) := if t = 3 then 38 else 21 + 7 * t

private theorem pair (M n u a m v b d e : ℕ)
    (h : 3 ≤ n ∧ n < m ∧ m ≤ K ∧ AdmissibleWidth n u ∧ AdmissibleWidth m v ∧
      d < M - 1 ∧ e < M - 1 ∧
      errors (M - 1 - 1) (dropTick d (pulse n u a)) (dropTick e (pulse m v b)) ≤ 2 * t)
    (hc : test K t M = true) : Identifies K t L ↔ M ≤ L := by
  obtain ⟨hn, hg, hm, hu, hv, hd, he, hw⟩ := h
  exact ⟨fun hi ↦ by
    by_contra! hl
    exact obstruction hn hg hm hu hv hd he hw (by omega) hi, (test_iff.mp hc).mono⟩

set_option maxHeartbeats 5000000 in
-- The kernel checks every phase pair through the indicated cutoff.
/-- All orders from three through the cutoff, with freely chosen loss positions. -/
theorem clean_iff (hk : 4 ≤ K) (hk' : K ≤ 8) : Identifies K 0 L ↔ clean K ≤ L := by
  interval_cases K
  · exact pair 11 3 1 1 4 1 2 8 3 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)
  · exact pair 14 4 1 1 5 1 2 11 4 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)
  · exact pair 15 5 2 1 6 2 3 0 5 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)
  · exact pair 18 6 2 1 7 2 3 0 6 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)
  · exact pair 21 7 2 1 8 2 3 0 7 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)

set_option maxHeartbeats 12000000 in
-- Each positive budget requires a longer scan of every phase pair.
/-- Substitutions are charged after the surviving ticks have been aligned. -/
theorem eight_iff (ht : t ≤ 3) : Identifies 8 t L ↔ eight t ≤ L := by
  interval_cases t
  · exact clean_iff (by decide) le_rfl
  · exact pair 28 7 2 1 8 2 3 0 7 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)
  · exact pair 35 7 2 1 8 2 4 0 14 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)
  · exact pair 38 7 2 1 8 2 3 34 15 (by unfold AdmissibleWidth; decide +kernel) (by decide +kernel)

end TDCSG.Walls.DeletedPulse

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ThreeEdges
public import TDCSG.Walls.DeletedThreshold

/-!
# Small positive substitution budgets at cutoffs nine and ten

Each sharp pair uses the two largest orders, with independent losses at the listed
original tick indices. The deciding scan checks every admissible order and phase.
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open EdgeCrossover (AdmissibleWidth candidates mem_candidates pulse)
open PulseDuration (common_record_iff errors)

/-- Exact nominal durations at cutoff nine for budgets zero through four. -/
def nineSmall (t : ℕ) : ℕ := [23, 32, 39, 42, 48][t]?.getD 0

/-- Exact nominal durations at cutoff ten for budgets zero through six. -/
def tenSmall (t : ℕ) : ℕ := [26, 35, 44, 47, 53, 56, 62][t]?.getD 0

private def topTest (K t L : ℕ) : Bool :=
  (candidates (K - 1)).all fun (n, u, a) ↦
    (candidates K).all fun (m, v, b) ↦ m != K ||
      decide (2 * t < scan (2 * t) (pulse n u a) (pulse m v b) (L - 1) 0 0 0 0)

private theorem phase_mod (n w a : ℕ) : pulse n w (a % n) = pulse n w a := by
  funext i
  simp [pulse, Nat.add_mod_mod]

private theorem topTest_extend {K t L : ℕ} (hprev : Identifies (K - 1) t L)
    (hc : topTest K t L = true) : Identifies K t L := by
  refine ⟨hprev.1, ?_⟩
  intro n m u v a b d e hn hnm hm hu hv hd he z hx hy
  rcases lt_or_eq_of_le hm with hm | rfl
  · exact hprev.2 hn hnm (by omega) hu hv hd he z hx hy
  have hL : L - 1 + 1 = L := by have := hprev.1; omega
  simp only [topTest, List.all_eq_true] at hc
  have h := hc _ (mem_candidates.mpr ⟨hn, by omega, hu, Nat.mod_lt a (by omega)⟩) _
    (mem_candidates.mpr ⟨by omega, le_rfl, hv, Nat.mod_lt b (by omega)⟩)
  simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq, phase_mod, scan_iff, hL] at h
  exact (h d hd e he).not_ge (common_record_iff.mp ⟨z, hx, hy⟩)

private theorem adjacent_pair {K t L M : ℕ} (u a v b d e : ℕ)
    (h : 3 ≤ K - 1 ∧ K - 1 < K ∧ AdmissibleWidth (K - 1) u ∧ AdmissibleWidth K v ∧
      d < M - 1 ∧ e < M - 1 ∧
      errors (M - 1 - 1) (dropTick d (pulse (K - 1) u a)) (dropTick e (pulse K v b)) ≤ 2 * t)
    (hc : Identifies K t M) : Identifies K t L ↔ M ≤ L := by
  obtain ⟨hn, hg, hu, hv, hd, he, hw⟩ := h
  refine ⟨fun hi ↦ ?_, hc.mono⟩
  by_contra! hl
  exact obstruction hn hg le_rfl hu hv hd he hw (by omega) hi

set_option maxHeartbeats 30000000 in
-- The kernel checks the new largest order against every smaller order.
/-- Each threshold through budget four at cutoff nine is set by orders eight and nine. -/
theorem nine_small_iff {t L : ℕ} (ht : t ≤ 4) : Identifies 9 t L ↔ nineSmall t ≤ L := by
  interval_cases t
  · exact clean_all_iff (by decide)
  · exact adjacent_pair 2 1 3 4 0 14 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend (eight_threshold_iff.mpr (by decide)) (by decide +kernel))
  · exact adjacent_pair 3 2 3 5 0 16 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend (eight_threshold_iff.mpr (by decide)) (by decide +kernel))
  · exact adjacent_pair 2 0 3 2 40 16 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend (eight_threshold_iff.mpr (by decide)) (by decide +kernel))
  · exact adjacent_pair 2 1 3 5 0 22 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend (eight_threshold_iff.mpr (by decide)) (by decide +kernel))

set_option maxHeartbeats 50000000 in
-- The six new scans cover every width and phase of order ten and its competitors.
/-- Each threshold through budget six at cutoff ten is set by orders nine and ten. -/
theorem ten_small_iff {t L : ℕ} (ht : t ≤ 6) : Identifies 10 t L ↔ tenSmall t ≤ L := by
  interval_cases t
  · exact clean_all_iff (by decide)
  · exact adjacent_pair 3 2 3 4 0 9 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend ((nine_small_iff (by decide)).mpr (by decide)) (by decide +kernel))
  · exact adjacent_pair 3 2 3 5 0 18 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend ((nine_small_iff (by decide)).mpr (by decide)) (by decide +kernel))
  · exact adjacent_pair 3 0 3 2 45 21 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend ((nine_small_iff (by decide)).mpr (by decide)) (by decide +kernel))
  · exact adjacent_pair 3 2 3 5 0 18 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend ((nine_small_iff (by decide)).mpr (by decide)) (by decide +kernel))
  · exact adjacent_pair 3 0 3 2 54 21 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend (topTest_extend (eight_threshold_iff.mpr (by decide)) (by decide +kernel))
        (by decide +kernel))
  · exact adjacent_pair 3 2 3 6 0 27 (by unfold AdmissibleWidth; decide +kernel)
      (topTest_extend (topTest_extend (eight_threshold_iff.mpr (by decide)) (by decide +kernel))
        (by decide +kernel))

end TDCSG.Walls.DeletedPulse

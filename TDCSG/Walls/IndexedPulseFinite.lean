/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Walls.IndexedPulseDuration

/-!
# A finite test for every substitution budget at a fixed cutoff
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset PulseDuration EdgeCrossover PulseCutoff

variable {K t L n m u v r P : ℕ} {s : List ℕ}


/-- Beyond this conservative bound the four/eight obstruction controls the proposal. -/
theorem proposed_tail (ht : K * K ≤ 2 * t) : proposed K t = 8 * t + 7 := by
  let q := (4 * t + 1).sqrt
  have hq : K ≤ q := Nat.le_sqrt.mpr (by omega)
  have hl : q * q ≤ 4 * t + 1 := Nat.sqrt_le _
  have hh : 4 * t + 1 < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
  rw [Nat.mul_succ, Nat.succ_mul q q] at hh
  have hu := Nat.mul_le_mul_left q (show K - 1 ≤ q by omega)
  have hq' : q ≤ 2 * t + 1 := by
    by_cases h : q < 2
    · omega
    have := Nat.mul_le_mul_right q (show 2 ≤ q by omega)
    omega
  rw [proposed, max_eq_left]
  unfold adjacent
  dsimp only
  rw [Nat.succ_mul (4 * t + 1).sqrt]
  unfold q at *
  split_ifs <;> omega

private theorem row_mono (h : (P, s) ∈ rows K) : Monotone (pos s P) := by
  have hd := (row_bounds h).1
  obtain ⟨n, m, u, v, r, _, _, _, _, _, _, rfl, rfl⟩ := mem_rows.mp h
  exact (strictMono_pos (row_periodic n m u v r) hd).monotone

private theorem density (h : (P, s) ∈ rows K)
    (hc : ∀ t < K * K, Valid s P (2 * t + 1) (proposed K t)) : P ≤ 4 * s.length := by
  obtain ⟨hd, _, hp⟩ := row_bounds h
  by_contra! hn
  let k := (K * K - 1) / s.length
  have hk : 4 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hl : k * s.length ≤ K * K - 1 := Nat.div_mul_le_self _ _
  have hu : K * K - 1 < k * s.length + s.length := Nat.lt_div_mul_add hd
  have hg := (gap_le hd).mp (hc (k * s.length) (by omega)).2 0
  rw [zero_add, ← Nat.mul_assoc, add_comm _ 1, pos_add hd, proposed_tail (by omega)] at hg
  have hm := row_mono h (Nat.zero_le 1)
  have hw := Nat.mul_le_mul_left k (show 4 * s.length + 1 ≤ P by omega)
  rw [Nat.mul_succ, Nat.mul_left_comm] at hw
  rw [Nat.mul_assoc] at hg
  omega

private theorem dense_row (h : (P, s) ∈ rows K) (hp : P ≤ 2 * s.length) (ht : K * K ≤ t) :
    Valid s P (2 * t + 1) (8 * t + 7) := by
  obtain ⟨hd, hs, hk⟩ := row_bounds h
  refine ⟨hd, (gap_le hd).mpr fun i ↦ ?_⟩
  let k := t / s.length
  have hl : k * s.length ≤ t := Nat.div_mul_le_self _ _
  have hu : t < k * s.length + s.length := Nat.lt_div_mul_add hd
  have hm : 2 * t + 1 ≤ (2 * k + 2) * s.length := by rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hw := Nat.mul_le_mul_left k hp
  rw [Nat.mul_left_comm] at hw
  refine (row_mono h (Nat.add_le_add_left hm i)).trans ?_
  rw [pos_add hd, Nat.add_mul, Nat.mul_assoc]
  omega

/-- Propagation by one row of mismatches, with a direct bound on the denser rows. -/
theorem all_rows (h : (P, s) ∈ rows K)
    (hc : ∀ t < K * K, Valid s P (2 * t + 1) (proposed K t)) (t : ℕ) :
    Valid s P (2 * t + 1) (proposed K t) := by
  obtain ⟨hd, hs, hk⟩ := row_bounds h
  have hp := density h hc
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < K * K
    · exact hc t ht
    rw [proposed_tail (by omega)]
    by_cases h' : P ≤ 2 * s.length
    · exact dense_row h h' (by omega)
    have he := (ih (t - s.length) (by omega)).2
    rw [proposed_tail (by omega)] at he
    refine ⟨hd, (gap_le hd).mpr fun i ↦ ?_⟩
    rw [show i + (2 * t + 1) = i + (2 * (t - s.length) + 1) + 2 * s.length by omega,
      pos_add hd]
    have := (gap_le hd).mp he i
    omega

/-- A comparison of explicit finite maxima at fewer than `K²` substitutions is
necessary and sufficient for the proposed duration to be sharp for *every* budget. -/
theorem all_budgets_iff (hK : 8 ≤ K) :
    (∀ t L, EdgeCrossover.Identifies K t L ↔ proposed K t ≤ L) ↔
      ∀ t < K * K, duration K t = proposed K t := by
  constructor
  · intro h t _
    exact le_antisymm (duration_iff.mp ((h t _).mpr le_rfl))
      ((h t _).mp (duration_iff.mpr le_rfl))
  intro h t L
  by_cases ht : t < K * K
  · rw [duration_iff, h t ht]
  constructor
  · rw [proposed_tail (by omega)]
    exact four_eight_obstruction hK
  intro hl
  have he : EdgeCrossover.Identifies K t (proposed K t) := by
    refine identifies_iff_rows.mpr fun P s hs ↦ all_rows hs (fun j hj ↦ ?_) t
    exact identifies_iff_rows.mp (duration_iff.mpr (h j hj).le) hs
  exact duration_iff.mpr ((duration_iff.mp he).trans hl)

end TDCSG.Walls.IndexedPulse

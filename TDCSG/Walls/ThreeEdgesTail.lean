/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ThreeEdgesTailCheck

/-!
# Persistent linear one-loss thresholds at cutoffs nine and ten

The four suffix costs can be propagated together by eight ticks. The new orders
are already separated one tick before the order-four and order-eight witness.
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open EdgeCrossover (AdmissibleWidth pulse)
open PulseDuration (common_record_iff errors errors_mono)
open Threshold (Costs costs prepend_add prepend_map_add prepend_mono shift)
open ThreeEdges (pulse_tailCertificate startingBudget tailPotential tailPotential_le)

private theorem phase_shift (s n w a : ℕ) : shift s (pulse n w a) = pulse n w (s + a) := by
  funext i
  simp [shift, pulse, add_comm, add_left_comm]

private theorem tail_cost_lower {n m u v : ℕ} (hn : 3 ≤ n) (hnm : n < m)
    (hm : 9 ≤ m) (hm' : m ≤ 10) (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v)
    (a b k : ℕ) :
    let base := 8 * startingBudget m + 11
    (tailPotential (pulse n u a) (pulse m v b) base 6).map (· + 2 * k) ≤
      costs (pulse n u a) (pulse m v b) (8 * k + base) := by
  dsimp only
  let base := 8 * startingBudget m + 11
  change (tailPotential (pulse n u a) (pulse m v b) base 6).map (· + 2 * k) ≤
    costs (pulse n u a) (pulse m v b) (8 * k + base)
  induction k generalizing a b with
  | zero => simpa [Costs.map] using tailPotential_le (pulse n u a) (pulse m v b) base 6
  | succ k ih =>
    have hi := ih (8 + a) (8 + b)
    rw [← phase_shift 8 n u a, ← phase_shift 8 m v b] at hi
    have hs := prepend_mono (pulse n u a) (pulse m v b) 8 hi
    rw [prepend_map_add] at hs
    have hstep := (pulse_tailCertificate hn hnm hm hm' hu hv a b).2
    have h := Costs.le_trans (Costs.map_add_le hstep (2 * k)) hs
    have hadd (p : Costs) : (p.map (· + 2)).map (· + 2 * k) = p.map (· + 2 * (k + 1)) := by
      cases p
      simp [Costs.map, Nat.mul_succ, add_comm, add_assoc]
    rw [hadd] at h
    rw [show 8 * (k + 1) + base = 8 + (8 * k + base) by omega, costs, prepend_add]
    exact h

private theorem new_order_lower {n m u v t : ℕ} (hn : 3 ≤ n) (hnm : n < m) (hm : 9 ≤ m)
    (hm' : m ≤ 10) (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v)
    (ht : startingBudget m ≤ t) (a b d e : ℕ) :
    2 * t < errors (8 * t + 11) (dropTick d (pulse n u a)) (dropTick e (pulse m v b)) := by
  let base := 8 * startingBudget m + 11
  let k := t - startingBudget m
  have hp := (pulse_tailCertificate hn hnm hm hm' hu hv a b).1
  have hc := (tail_cost_lower hn hnm hm hm' hu hv a b k).2.2.2
  have he := Threshold.costs_le_errors (pulse n u a) (pulse m v b) (8 * k + base) d e
  have h := hc.trans he
  change (tailPotential (pulse n u a) (pulse m v b) base 6).neither + 2 * k ≤ _ at h
  have hbase : 8 * k + base = 8 * t + 11 := by unfold k base; omega
  rw [hbase] at h
  change 2 * startingBudget m + 1 ≤ (tailPotential (pulse n u a) (pulse m v b) base 6).neither at hp
  unfold k at h
  omega

/-- Every pair with maximum order nine separates at least one nominal tick before
four/eight for every budget from five onward. -/
theorem order_nine_distance_lower {n u v t : ℕ} (hn : 3 ≤ n) (hnm : n < 9)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth 9 v) (ht : 5 ≤ t) (a b d e : ℕ) :
    2 * t < errors (8 * t + 11) (dropTick d (pulse n u a)) (dropTick e (pulse 9 v b)) :=
  new_order_lower hn hnm le_rfl (by decide) hu hv ht a b d e

/-- Every pair with maximum order ten separates at least one nominal tick before
four/eight for every budget from seven onward. -/
theorem order_ten_distance_lower {n u v t : ℕ} (hn : 3 ≤ n) (hnm : n < 10)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth 10 v) (ht : 7 ≤ t) (a b d e : ℕ) :
    2 * t < errors (8 * t + 11) (dropTick d (pulse n u a)) (dropTick e (pulse 10 v b)) :=
  new_order_lower hn hnm (by decide) le_rfl hu hv ht a b d e

private theorem linear_tail {K t L : ℕ} (hK : 9 ≤ K) (hK' : K ≤ 10)
    (ht : startingBudget K ≤ t) : Identifies K t L ↔ 8 * t + 13 ≤ L := by
  refine ⟨necessary (by omega), fun h ↦ Identifies.mono ⟨by omega, ?_⟩ h⟩
  intro n m u v a b d e hn hnm hm hu hv _ _ z hx hy
  have ht' : 4 ≤ t := by unfold startingBudget at ht; split_ifs at ht <;> omega
  have he := common_record_iff.mp ⟨z, hx, hy⟩
  by_cases hm' : m ≤ 8
  · exact (eight_distance_lower hn hnm hm' hu hv ht' a b d e).not_ge he
  have ht'' : startingBudget m ≤ t := by
    unfold startingBudget at ht ⊢
    split_ifs at ht ⊢ <;> omega
  have hl := new_order_lower hn hnm (by omega) (by omega) hu hv ht'' a b d e
  exact (hl.trans_le (errors_mono (by omega) _ _)).not_ge he

/-- The persistent sharp linear nominal duration at cutoff nine. -/
theorem nine_tail_iff {t L : ℕ} (ht : 5 ≤ t) : Identifies 9 t L ↔ 8 * t + 13 ≤ L :=
  linear_tail le_rfl (by decide) ht

/-- The persistent sharp linear nominal duration at cutoff ten. -/
theorem ten_tail_iff {t L : ℕ} (ht : 7 ≤ t) : Identifies 10 t L ↔ 8 * t + 13 ≤ L :=
  linear_tail (by decide) le_rfl ht

end TDCSG.Walls.DeletedPulse

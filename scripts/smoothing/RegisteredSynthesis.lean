/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.Smoothing.DriftIndices
import TDCSG.Walls.IndexedPulse
import TDCSG.Physics.MemoryBudget

/-!
# Registered observations and common motion budgets

Check with `lake env lean scripts/smoothing/RegisteredSynthesis.lean`.
-/

namespace TDCSG.RegisteredSynthesis

open Finset Walls.IndexedPulse Walls.EdgeCrossover
open Smoothing.DriftIndices Smoothing.SlowResonance

variable {t L : ℕ} {d : ℝ}

/-- Exactly when all hard orders through eight are distinguishable but the two
logistic orders still admit a common record. Both tests optimize over phases. -/
theorem separation_iff (hd : (8 * t + 6 : ℝ) * |d| / 8 < 3 / 25) :
    Identifies 8 t L ∧ ambiguous (9 / 25) d L t ↔ 3 ≤ t ∧ d < 0 ∧ L = 8 * t + 7 := by
  rw [eight_iff, eight, signed_cutoff hd]
  by_cases hn : d < 0 <;> simp [hn] <;> split_ifs <;> omega

/-- Fix the two witness phases and retain the clock labels. A slowdown
already suffices. Otherwise the masks must cover a disagreement. -/
theorem masked_iff (hd : (8 * t + 6 : ℝ) * |d| / 8 < 3 / 25) (A B : Finset ℕ) :
    let J := 8 * t + 6
    Possible (J + 1) t t A B (short d (earlyRise J d)) (long d (middleOffset J d)) ↔
      d < 0 ∨ ∃ i ∈ A ∪ B, i ≤ J ∧ (i % 8 = 6 ∨ i % 8 = 7) := by
  intro J
  have hj : J % 8 = 6 := by unfold J; omega
  have hv : J * |d| / 8 < 3 / 25 := by unfold J; push_cast; exact hd
  let S := fun l ↦ changes l (pulse 4 2 2) (pulse 8 2 6)
  have hc (l) : #(S l) = 2 * (l / 8) + (l % 8 - 6) := four_eight_witness
  rw [possible_iff, terminal_indices hj hv]
  by_cases hn : d < 0
  · rw [ite_eq_left hn]
    refine ⟨fun _ ↦ Or.inl hn, fun _ ↦ ?_⟩
    exact (card_le_card sdiff_subset).trans
      ((hc J).trans_le (by unfold J; omega))
  rw [ite_eq_right hn, or_iff_right hn]
  have he : #(S (J + 1)) = 2 * t + 1 := by rw [hc]; unfold J; omega
  have hm (i) : i ∈ S (J + 1) ↔ i ≤ J ∧ (i % 8 = 6 ∨ i % 8 = 7) := by
    simp only [S, four_eight_changes, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · intro h
    by_contra hbad
    have hdis : Disjoint (S (J + 1)) (A ∪ B) :=
      disjoint_left.mpr fun i hi hi' ↦ hbad ⟨i, hi', (hm i).mp hi⟩
    change #(S (J + 1) \ (A ∪ B)) ≤ t + t at h
    rw [sdiff_eq_self_of_disjoint hdis, he] at h
    omega
  rintro ⟨i, hi, hi'⟩
  have hlt : S (J + 1) \ (A ∪ B) ⊂ S (J + 1) :=
    ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h ((hm i).mpr hi'))).2 hi⟩
  apply Nat.lt_succ_iff.mp
  exact (card_lt_card hlt).trans_le (he.trans_le (by omega : 2 * t + 1 ≤ t + t + 1))

open Physics.SurplusMemory Physics.SpinWrap

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] {B : ℕ} {z : ℂ} {r : ℝ}

/-- Order eight with a tenth-radius patch. The first inequality counts common
planar actions, the second counts frame-preserving targets for one letter. -/
theorem pooled_bounds {X : I ↪ sites 8 8 (1 / 10) z} {Y : I × J ↪ sites 8 8 (1 / 10) z}
    (h : Pooled r B X Y) (hr : 0 < r) :
    3 * Fintype.card J ^ Fintype.card I + 4 ≤ 7 ^ (B + 1) ∧
    25 * Fintype.card J ≤ (8 * B + 7) ^ 2 := by
  constructor
  · rw [← spellings_eight]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h.joint (by decide) (by decide) hr.le)) _
  have hg := h.geometric (by decide) hr (by norm_num)
  rw [Nat.lcm_self, siteBound, show Nat.totient 8 / 2 - 1 = 1 by decide, pow_one] at hg
  have hb : 25 * (Fintype.card J : ℝ) ≤ (8 * (B : ℝ) + 7) ^ 2 := by
    linarith
  exact_mod_cast hb

/-- With two letters, a pool of 29 fails only the spelling count at three
blocks. A pool of 61 fails only the geometric count at four blocks. -/
example :
    (3 * 29 ^ 2 + 4 > 7 ^ (3 + 1) ∧ 25 * 29 ≤ (8 * 3 + 7) ^ 2) ∧
    (3 * 61 ^ 2 + 4 ≤ 7 ^ (4 + 1) ∧ 25 * 61 > (8 * 4 + 7) ^ 2) := by
  decide

example : Identifies 8 3 31 ∧ ambiguous (9 / 25) (-1 / 100) 31 3 :=
  (separation_iff (by norm_num)).mpr (by norm_num)

/-- At the speedup, two single-tick masks with the same cardinality give
opposite answers for the very same logistic phases. -/
example :
    let x := short (1 / 100) (earlyRise 30 (1 / 100))
    let y := long (1 / 100) (middleOffset 30 (1 / 100))
    Possible 31 3 3 {30} ∅ x y ∧ ¬Possible 31 3 3 {29} ∅ x y := by
  have h := masked_iff (t := 3) (d := 1 / 100) (by norm_num)
  exact ⟨(h {30} ∅).mpr (by norm_num), mt (h {29} ∅).mp (by norm_num)⟩

#print axioms separation_iff
#print axioms masked_iff
#print axioms pooled_bounds

end TDCSG.RegisteredSynthesis

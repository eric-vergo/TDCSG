/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing
import TDCSG.Physics.SharedClock

/-!
# Registration, permutation and the first mismatch of two disagreement sets

Run `lake env lean scripts/smoothing/RegisteredPeriod.lean`.
-/

open TDCSG TDCSG.Smoothing TDCSG.Smoothing.RegisteredPeriod
open TDCSG.Smoothing.DriftIndices TDCSG.Smoothing.SlowResonance TDCSG.Smoothing.DetunedLoss
open TDCSG.Walls.DeletedPulse
open TDCSG.Walls.IndexedPulse (changes)
open TDCSG.Walls.EdgeCrossover (pulse)
open TDCSG.Physics.SharedClock

namespace RegisteredPeriodChecks

example (x y : ℝ) (k : ℕ) :
    ((∀ i, short 0 x (i + k) = short 0 x i) ↔ 4 ∣ k) ∧
    ((∀ i, long 0 y (i + k) = long 0 y i) ↔ 8 ∣ k) := by
  have h := logistic (w := 9 / 25) (d := 0) (by norm_num) (by norm_num) (by norm_num) x y
  rw [short, long, h.1, h.2]
  constructor
  · simpa only [signal, add_div, zero_div, add_zero, Nat.cast_one, mul_one, Nat.cast_ofNat] using
      bit_period_iff (n := 4) (a := 1) (w := 9 / 25) (by decide) (by decide)
        (by norm_num) (by norm_num) (x / 4) k
  simpa only [signal, add_div, zero_div, add_zero, Nat.cast_one, mul_one, Nat.cast_ofNat] using
    bit_period_iff (n := 8) (a := 1) (w := 9 / 25) (by decide) (by decide)
      (by norm_num) (by norm_num) (y / 8) k

example (x : ℝ) : ¬ ∀ i, short (-8 / 225) x (i + 75) = short (-8 / 225) x i :=
  mt (negative_periods x 0 75).1.mp (by decide)

example (y : ℝ) : ¬ ∀ i, long (8 / 175) y (i + 35) = long (8 / 175) y i :=
  mt (positive_periods 0 y 35).2.mp (by decide)

example : ¬ Identifies 8 3 37 ∧ ¬ lost 0 37 3 := by
  rw [eight_threshold_iff, zero_iff (by decide)]
  decide

example : Identifies 8 4 45 ↔ ¬ lost 0 45 4 :=
  (threshold_iff 4).mpr (by decide) 45 (by decide)

private theorem negative_rows (u v : ℕ) :
    short (-8 / 225) (u / 450) = row 4 9 224 u ∧
    long (-8 / 225) (v / 450) = row 8 9 224 v := by
  have h := logistic (w := 9 / 25) (d := -8 / 225) (by norm_num) (by norm_num)
    (by norm_num) (u / 450) (v / 450)
  rw [short, long, h.1, h.2]
  have H (p : ℕ) := realize (p := p) (δ := -8 / 225) (a := 224) (b := 9)
  rw [show (450 : ℝ) = 50 * ↑(9 : ℕ) by norm_num]
  exact ⟨H 4 (by decide) (by decide) (by norm_num) u, H 8 (by decide) (by decide) (by norm_num) v⟩

set_option maxRecDepth 4096 in
-- Moving one phase off the endpoint changes the full count of hits from 82 to 81.
theorem unmatched :
    ¬ ((List.range 225).map (short (-8 / 225) 0)).Perm
      ((List.range 225).map (long (-8 / 225) (1 / 450))) := by
  have h := negative_rows 0 1
  simp only [Nat.cast_zero, Nat.cast_one, zero_div] at h
  rw [h.1, h.2]
  intro hp
  have h₁ : ((List.range 225).map (row 4 9 224 0)).count true = 82 := by decide +kernel
  have h₂ : ((List.range 225).map (row 8 9 224 1)).count true = 81 := by decide +kernel
  exact (by decide : (82 : ℕ) ≠ 81) (h₁.symm.trans ((hp.count_eq true).trans h₂))

-- Doubling is not a permutation on the eight-tick resonant cycle.
theorem even :
    ¬ ((List.range 8).map (short 0 0)).Perm ((List.range 8).map (long 0 0)) := by
  have h := logistic (w := 9 / 25) (d := 0) (by norm_num) (by norm_num) (by norm_num) 0 0
  have h₁ := realize (p := 4) (δ := 0) (a := 25) (b := 1)
    (by decide) (by decide) (by norm_num) 0
  have h₂ := realize (p := 8) (δ := 0) (a := 25) (b := 1)
    (by decide) (by decide) (by norm_num) 0
  norm_num at h₁ h₂
  rw [short, long, h.1, h.2, h₁, h₂]
  intro hp
  exact (by decide : (4 : ℕ) ≠ 3) (hp.count_eq true)

-- On the smooth and hard witnesses, equality of disagreement sets first
-- breaks at survivor index 36. L counts survivors here.
theorem same_changes (L : ℕ) :
    changes L (dropTick 7 (short (-8 / 225) (904 / 450)))
      (dropTick 2 (long (-8 / 225) (2705 / 450))) =
      changes L (dropTick 4 (pulse 4 1 0)) (dropTick 7 (pulse 8 2 1)) ↔ L ≤ 36 := by
  have h := negative_rows 904 2705
  simp only [Nat.cast_ofNat] at h
  rw [h.1, h.2, four_eight_survivor_changes]
  simp only [Finset.ext_iff, changes, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro he
    by_contra! H
    have hi := (he 36).mp ⟨H, by decide +kernel⟩
    omega
  intro hL i
  apply and_congr_right
  intro hi
  have test : ∀ j : Fin 36,
      dropTick 7 (row 4 9 224 904) j ≠ dropTick 2 (row 8 9 224 2705) j ↔
      11 ≤ j.val ∧ (j.val % 8 = 3 ∨ j.val % 8 = 6) := by decide +kernel
  exact test ⟨i, hi.trans_le hL⟩

-- The permutation of time labels cannot be required as a physical pair
-- displacement at two adjacent registrations of the level-n clock.
theorem doubling {n a : ℕ} [NeZero n] {δ : ℝ} (hn : 3 ≤ n) (ho : Odd n)
    (ha : a.Coprime n) (hδ : |δ| ≤ 1) (hr : (1 + δ / 8) / 8 = (a : ℝ) / n) (x : ℝ) :
    ((List.range n).map (short δ x)).Perm ((List.range n).map (long δ (2 * x))) ∧
      ∀ (u : Circle) (R : ℝ), ¬ ∃ w, Shared u R {0, 1} (0 : ZMod n) 1 0 2 w := by
  refine ⟨matched_perm hδ ho x ((periods hδ hn ho ha hr x (2 * x) n).2.mpr dvd_rfl), ?_⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  rintro u R ⟨w, hw⟩
  have hne : (2 : ZMod n) - 0 ≠ 1 - 0 := by simp [one_add_one_eq_two.symm]
  exact (Physics.SharedClock.necessary hne hw).1 0 (by simp) (by simp)

#print axioms bit_period_iff
#print axioms matched
#print axioms periods
#print axioms matched_perm
#print axioms negative_periods
#print axioms positive_periods
#print axioms RegisteredPeriod.negative
#print axioms RegisteredPeriod.positive
#print axioms threshold_iff
#print axioms unmatched
#print axioms even
#print axioms same_changes
#print axioms doubling

end RegisteredPeriodChecks

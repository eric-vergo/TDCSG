/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FiniteClockSamples
public import TDCSG.Continuation.ReturnResolvent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# The finite inverse for a marked return clock

Five real readings recover the offset, gain, reflected cut fraction and
contracting base. Reflection of the cut and subdivision of the grid are
the exact ambiguities when the original Cayley base is unknown.
-/

@[expose] public section

open Real TDCSG.Continuation.ReturnResolvent

namespace TDCSG.Continuation.FiniteClock

noncomputable section

variable {n m a b : ℕ} {w z u g v h : ℝ}

/-- Logarithmic scale of a grid of size `m` at Cayley base `w`. -/
def scale (m : ℕ) (w : ℝ) : ℝ := m * -log w

/-- The finite matrix inverse on the positive real axis, at any real power. -/
theorem reading_profile (ha : a ≤ n + 1) (hw : 0 < w) (x : ℝ) :
    reading n a (w ^ x) =
      profile (scale (n + 1) w) (scale (n + 1) w - scale (2 * a) w) x := by
  have hpos := rpow_pos_of_pos hw x
  rw [reading_eq ha (by positivity) (by positivity), kernel, profile_eq, rpow_def_of_pos hw]
  simp only [← exp_nat_mul, scale, Nat.cast_sub ha]
  push_cast
  congr 3 <;> ring

private theorem bounds (ha : 0 < a) (ha' : 2 * a ≤ n) (hw : w ∈ Set.Ioo 0 1) :
    0 ≤ scale n w - scale (2 * a) w ∧ scale n w - scale (2 * a) w < scale n w := by
  have hpos := neg_pos.mpr (log_neg hw.1 hw.2)
  exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ha') hpos.le),
    sub_lt_self _ (mul_pos (by positivity) hpos)⟩

/-- A matching profile recovers the scale of the normalized clock and
determines every integer subdivision test, even if no such integer exists. -/
theorem fit {A B : ℝ} (ha : 0 < a) (ha' : 2 * a ≤ n + 1) (hw : w ∈ Set.Ioo 0 1)
    (hB : 0 ≤ B) (hA : B < A) (hg : g ≠ 0) {p : Finset ℝ} (hp : 5 ≤ p.card)
    (hpos : ∀ x ∈ p, 0 < x)
    (he : ∀ x ∈ p, u + g * reading n a (w ^ x) = v + h * profile A B x) :
    u = v ∧ g = h ∧ w ^ (2 * a) = exp (B - A) ∧
      ∀ q : ℕ, n + 1 = a * q ↔ 2 * A = q * (A - B) := by
  simp_rw [reading_profile (show a ≤ n + 1 by omega) hw.1] at he
  obtain ⟨hd, hc⟩ := bounds ha ha' hw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := five_samples hd hc hB hA hg hp hpos he
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [sub_right_comm, sub_self, zero_sub, scale, mul_neg, neg_neg,
      exp_nat_mul, exp_log hw.1]
  · intro q
    rw [sub_sub_cancel, scale, scale]
    have hlog := neg_pos.mpr (log_neg hw.1 hw.2)
    have equiv : n + 1 = a * q ↔ ((n + 1 : ℕ) : ℝ) = a * (q : ℝ) := by norm_cast
    rw [equiv, ← mul_left_inj' (show 2 * -log w ≠ 0 by positivity)]
    push_cast
    constructor <;> intro hh <;> linarith

private theorem parameters (hb : 0 < b) (hw : 0 < w) (hw' : w < 1) (hz : 0 < z) :
    (scale n w = scale m z ∧ scale n w - scale (2 * a) w = scale m z - scale (2 * b) z) ↔
      n * b = m * a ∧ w ^ (2 * a) = z ^ (2 * b) := by
  have base : w ^ (2 * a) = z ^ (2 * b) ↔ scale (2 * a) w = scale (2 * b) z := by
    rw [← exp_log hw, ← exp_log hz, ← exp_nat_mul, ← exp_nat_mul, exp_eq_exp]
    simp only [scale, log_exp, mul_neg, neg_inj]
  rw [base]
  have hpos := neg_pos.mpr (log_neg hw hw')
  constructor
  · rintro ⟨hA, hB⟩
    have he : scale (2 * a) w = scale (2 * b) z := by linarith
    refine ⟨?_, he⟩
    suffices h : (n : ℝ) * b = (m : ℝ) * a by exact_mod_cast h
    apply mul_right_cancel₀ (show 2 * -log w ≠ 0 by positivity)
    unfold scale at hA he
    push_cast at he
    linear_combination 2 * (b : ℝ) * hA - (m : ℝ) * he
  · rintro ⟨hr, he⟩
    have hA : scale n w = scale m z := by
      have h : (n : ℝ) * b = (m : ℝ) * a := by exact_mod_cast hr
      apply mul_right_cancel₀ (show 2 * (b : ℝ) ≠ 0 by positivity)
      unfold scale at he ⊢
      push_cast at he
      linear_combination 2 * -log w * h + (m : ℝ) * he
    exact ⟨hA, by rw [hA, he]⟩

/-- For cuts reflected into the first half, agreement at five positive arguments
is equivalent to equality of calibrations, cut fractions and normalized bases. -/
theorem readings_iff (ha : 0 < a) (ha' : 2 * a ≤ n + 1) (hb : 0 < b) (hb' : 2 * b ≤ m + 1)
    (hw : w ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) (hg : g ≠ 0)
    {p : Finset ℝ} (hp : 5 ≤ p.card) (hpos : ∀ x ∈ p, 0 < x) :
    (∀ x ∈ p, u + g * reading n a (w ^ x) = v + h * reading m b (z ^ x)) ↔
      u = v ∧ g = h ∧ (n + 1) * b = (m + 1) * a ∧ w ^ (2 * a) = z ^ (2 * b) := by
  simp_rw [reading_profile (show a ≤ n + 1 by omega) hw.1,
    reading_profile (show b ≤ m + 1 by omega) hz.1]
  rw [← parameters hb hw.1 hw.2 hz.1]
  obtain ⟨hB, hA⟩ := bounds ha ha' hw
  obtain ⟨hD, hC⟩ := bounds hb hb' hz
  refine ⟨five_samples hB hA hD hC hg hp hpos, ?_⟩
  rintro ⟨rfl, rfl, h₁, h₂⟩ x _
  rw [h₂, h₁]

/-- Reflection preserves the marked reading. -/
theorem reflect (ha : a ≤ n + 1) (hw : 0 < w) :
    reading n a w = reading n (min a (n + 1 - a)) w := by
  rw [reading_eq ha (by positivity) (by positivity),
    reading_eq (le_trans (min_le_left _ _) ha) (by positivity) (by positivity)]
  rcases min_choice a (n + 1 - a) with h | h
  · rw [h]
  · rw [h, kernel, kernel, Nat.sub_sub_self ha, add_comm ((w ^ 2) ^ a)]

/-- All interior cuts, without choosing a side of the midpoint in advance. -/
theorem interior_readings_iff (ha : 0 < a) (ha' : a < n + 1) (hb : 0 < b) (hb' : b < m + 1)
    (hw : w ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) (hg : g ≠ 0)
    {p : Finset ℝ} (hp : 5 ≤ p.card) (hpos : ∀ x ∈ p, 0 < x) :
    (∀ x ∈ p, u + g * reading n a (w ^ x) = v + h * reading m b (z ^ x)) ↔
      u = v ∧ g = h ∧ (n + 1) * min b (m + 1 - b) = (m + 1) * min a (n + 1 - a) ∧
        w ^ (2 * min a (n + 1 - a)) = z ^ (2 * min b (m + 1 - b)) := by
  have he (x : ℝ) := reflect ha'.le (rpow_pos_of_pos hw.1 x)
  have he' (x : ℝ) := reflect hb'.le (rpow_pos_of_pos hz.1 x)
  simp_rw [he, he']
  exact readings_iff (by omega) (by omega) (by omega) (by omega) hw hz hg hp hpos

end

end TDCSG.Continuation.FiniteClock

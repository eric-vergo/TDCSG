/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SlowResonanceGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opposite pairs in each block of eight
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.SlowResonance

open Int Finset Walls.PulseDuration

variable {w : ℝ}

def block (w x y d : ℝ) : ℝ :=
  ∑ j ∈ range 8, loss (signal w x d 4 j) (signal w y d 8 j)

private theorem opposite (hw : 0 ≤ w) (hw' : w < 1 / 2) (t : ℝ) :
    ¬(bit w t = true ∧ bit w (t + 1 / 2) = true) ∧
      (bit w (2*t) = true → bit w t = true ∨ bit w (t + 1 / 2) = true) := by
  have ha := fract_nonneg t
  have hb := fract_lt_one t
  simp only [bit, decide_eq_true_eq]
  by_cases h : fract t < 1 / 2
  · unfold fract at *
    have he : ⌊t + 1 / 2⌋ = ⌊t⌋ := floor_eq_iff.mpr (by constructor <;> linarith)
    have hf : ⌊2*t⌋ = 2 * ⌊t⌋ := by
      rw [floor_eq_iff, Int.cast_mul, Int.cast_ofNat]
      constructor <;> linarith
    rw [he, hf, Int.cast_mul, Int.cast_ofNat]
    exact ⟨fun e ↦ by linarith [e.2], fun e ↦ Or.inl (by linarith)⟩
  unfold fract at *
  have he : ⌊t + 1 / 2⌋ = ⌊t⌋ + 1 := by
    rw [floor_eq_iff, Int.cast_add, Int.cast_one]
    constructor <;> linarith
  have hf : ⌊2*t⌋ = 2 * ⌊t⌋ + 1 := by
    rw [floor_eq_iff, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    constructor <;> linarith
  rw [he, hf, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  exact ⟨fun e ↦ by linarith [e.1], fun e ↦ Or.inr (by linarith)⟩

def grid (W x : ℝ) : ℝ := (⌊x⌋ : ℝ) + ⌊W-x⌋ + 1

/-- Every long hit forces a mismatch in its opposite pair. Common rises attain
the bound for every position of the frozen grid, including endpoint ties. -/
theorem frozen (hw : 0 ≤ w) (hw' : w < 1 / 2) (x y : ℝ) :
    grid (8*w) y ≤ block w x y 0 ∧ block w y y 0 ≤ grid (8*w) y := by
  have he : grid (8*w) y = ∑ j ∈ range 8, digit (signal w y 0 8 j) := by
    simpa [grid, signal] using (sum_digit 8 (by decide) hw (by linarith) y).symm
  rw [he]
  unfold block
  rw [show 8 = 4 + 4 from rfl, sum_range_add, sum_range_add, sum_range_add,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have hshort (a : ℝ) (j : ℕ) : signal w a 0 4 (4+j) = signal w a 0 4 j := by
    norm_num [signal, bit]
    rw [show (a+(4+j))/4 = (a+j)/4+1 by ring, fract_add_one]
  have hp (j : ℕ) :
      ¬(signal w y 0 8 j = true ∧ signal w y 0 8 (4+j) = true) ∧
      (signal w y 0 4 j = true → signal w y 0 8 j = true ∨ signal w y 0 8 (4+j) = true) := by
    norm_num [signal]
    rw [show (y+(4+j))/8 = (y+j)/8+1 / 2 by ring, show (y+j)/4 = 2*((y+j)/8) by ring]
    simpa using opposite hw hw' ((y+j)/8)
  constructor
  · apply sum_le_sum
    intro j _
    have h := (hp j).1
    rw [hshort]
    cases signal w x 0 4 j <;> cases e : signal w y 0 8 j <;>
      cases e' : signal w y 0 8 (4+j) <;> norm_num [e, e'] at h <;> norm_num [digit, loss]
  apply sum_le_sum
  intro j _
  have h := (hp j).2
  rw [hshort]
  cases e₁ : signal w y 0 4 j <;> cases e : signal w y 0 8 j <;>
    cases e' : signal w y 0 8 (4+j) <;> norm_num [e₁, e, e'] at h <;> norm_num [digit, loss]

private theorem triangle (a b c d : Bool) :
    |loss a b - loss c d| ≤ loss a c + loss b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [loss]

private theorem compare_block (hw : 0 ≤ w) (hw' : w < 1 / 2) (x y d : ℝ) :
    |block w x y d - block w x y 0| ≤
      2 * direction d * (variation (4*w) (x+d) - variation (4*w) x) +
        direction d * (variation (8*w) (y+d) - variation (8*w) y) := by
  unfold block
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (add_le_add
    (moving_sum_short hw (by linarith) x d) (moving_sum hw (by linarith) y d)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ triangle _ _ _ _

private theorem grid_bound (W y d : ℝ) (hd : d ≠ 0) :
    |grid W y - (ramp W (y+d) - ramp W y) / d| ≤
      direction d * (variation W (y+d) - variation W y) := by
  have h := ramp_bounds W y (y+d)
  rw [add_sub_cancel_left] at h
  unfold grid variation direction
  have mono {a b : ℝ} (hab : a ≤ b) : (⌊a⌋ : ℝ) ≤ ⌊b⌋ := by
    exact_mod_cast floor_mono hab
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  rcases hd.lt_or_gt with hd | hd
  · rw [ite_eq_right hd.not_ge, ← le_sub_iff_add_le', ← sub_le_iff_le_add',
      div_le_iff_of_neg hd, le_div_iff_of_neg hd]
    have ha := mul_le_mul_of_nonpos_left (mono (show y+d ≤ y by linarith)) hd.le
    have hb := mul_le_mul_of_nonpos_left (mono (show W-y ≤ W-(y+d) by linarith)) hd.le
    constructor <;> linarith
  rw [ite_eq_left hd.le, ← le_sub_iff_add_le', ← sub_le_iff_le_add',
    div_le_iff₀ hd, le_div_iff₀ hd]
  have ha := mul_le_mul_of_nonneg_left (mono (show y ≤ y+d by linarith)) hd.le
  have hb := mul_le_mul_of_nonneg_left (mono (show W-(y+d) ≤ W-y by linarith)) hd.le
  constructor <;> linarith

def budget (w x y : ℝ) : ℝ := 2 * (variation (4*w) x + variation (8*w) y)

theorem block_bounds (hw : 0 ≤ w) (hw' : w < 1 / 2) (x y d : ℝ) (hd : d ≠ 0) :
    (ramp (8*w) (y+d) - ramp (8*w) y) / d ≤ block w x y d +
      direction d * (budget w (x+d) (y+d) - budget w x y) ∧
    block w y y d ≤ (ramp (8*w) (y+d) - ramp (8*w) y) / d +
      direction d * (budget w (y+d) (y+d) - budget w y y) := by
  have h := abs_le.mp (grid_bound (8*w) y d hd)
  have hf := frozen hw hw' x y
  have ha := abs_le.mp (compare_block hw hw' x y d)
  have hb := abs_le.mp (compare_block hw hw' y y d)
  unfold budget
  constructor <;> linarith

end TDCSG.Smoothing.SlowResonance

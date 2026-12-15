/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SlowResonanceRamp
public import TDCSG.Walls.PulseDurationBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

/-!
# Frozen and moving samples on two commensurate grids
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.SlowResonance

open Int Finset Walls.PulseDuration

/-- Closed arc with rise at zero. -/
def bit (w x : ℝ) : Bool := decide (fract x ≤ w)

/-- Phase and drift are in tick units. A block of eight advances the phase by
`d` beyond a whole number of turns. -/
def signal (w x d : ℝ) (p i : ℕ) : Bool :=
  bit w ((x + i * (1 + d / 8)) / p)

/-- Measured disagreement of short and long records over `N` blocks. -/
def mismatch (w d : ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  errors (N * 8) (signal w x d 4) (signal w y d 8)

def digit (b : Bool) : ℝ := if b then 1 else 0

def loss (a b : Bool) : ℝ := if a = b then 0 else 1

/-- Difference of the two edge counts, used to control changes without
discarding the direction of motion. -/
def variation (W x : ℝ) : ℝ := (⌊x⌋ : ℝ) - ⌊W - x⌋

def direction (d : ℝ) : ℝ := if 0 ≤ d then 1 else -1

variable {w x y d : ℝ}

private theorem digit_eq (hw : 0 ≤ w) (hw' : w < 1) (x : ℝ) :
    digit (bit w x) = (⌊x⌋ : ℝ) + ⌊w - x⌋ + 1 := by
  unfold digit bit
  simp only [decide_eq_true_eq]
  split_ifs with h
  · unfold fract at h
    have e : ⌊w - x⌋ = -⌊x⌋ := by
      rw [floor_eq_iff, Int.cast_neg]
      constructor <;> linarith [floor_le x]
    rw [e, Int.cast_neg]
    ring
  · unfold fract at h
    have e : ⌊w - x⌋ = -⌊x⌋ - 1 := by
      rw [floor_eq_iff, Int.cast_sub, Int.cast_one, Int.cast_neg]
      constructor <;> linarith [lt_floor_add_one x]
    rw [e, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring

private theorem changes (hw : 0 ≤ w) (hw' : w < 1) {u v : ℝ} (h : x ≤ u)
    (h' : u ≤ v) (h'' : v ≤ y) :
    loss (bit w u) (bit w v) ≤ variation w y - variation w x := by
  have he : loss (bit w u) (bit w v) = |digit (bit w u) - digit (bit w v)| := by
    cases bit w u <;> cases bit w v <;> norm_num [loss, digit]
  have mono {a b : ℝ} (hab : a ≤ b) : (⌊a⌋ : ℝ) ≤ ⌊b⌋ := by
    exact_mod_cast floor_mono hab
  rw [he, digit_eq hw hw', digit_eq hw hw', abs_le]
  unfold variation
  have ha := mono h
  have hb := mono h'
  have hc := mono h''
  have hd := mono (sub_le_sub_left h w)
  have he' := mono (sub_le_sub_left h' w)
  have hf := mono (sub_le_sub_left h'' w)
  constructor <;> linarith

private theorem rise (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    ∑ j ∈ range n, (⌊(x + j) / n⌋ : ℝ) = ⌊x⌋ := by
  simp_rw [add_div]
  rw [← Int.cast_sum, sum_floor_add_div, mul_div_cancel₀ x (by exact_mod_cast hn)]

private theorem fall (n : ℕ) (hn : n ≠ 0) (w x : ℝ) :
    ∑ j ∈ range n, (⌊w - (x + j) / n⌋ : ℝ) = (⌊n*w-x⌋ : ℝ) + 1 - n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← sum_range_reflect]
  have aux (j : ℕ) (hj : j ∈ range n) :
      w - (x + ↑(n - 1 - j : ℕ)) / n = w - x / n - 1 + 1/n + j/n := by
    rw [Nat.cast_sub (by have := mem_range.mp hj; omega),
      Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
    ring
  rw [sum_congr rfl (fun j hj ↦ by rw [aux j hj] : ∀ j ∈ range n,
    (⌊w - (x + ↑(n - 1 - j : ℕ)) / n⌋ : ℝ) = ↑⌊w - x/n - 1 + 1/n + j/n⌋)]
  rw [← Int.cast_sum, sum_floor_add_div]
  rw [show (n : ℝ) * (w - x/n - 1 + 1/n) = n*w-x + 1 - n by field_simp; ring,
    floor_sub_natCast, floor_add_one]
  push_cast
  ring

theorem sum_variation (n : ℕ) (hn : n ≠ 0) (w x : ℝ) :
    ∑ j ∈ range n, variation w ((x + j) / n) = variation (n*w) x + n - 1 := by
  unfold variation
  rw [sum_sub_distrib, rise _ hn, fall n hn]
  ring

theorem sum_digit (n : ℕ) (hn : n ≠ 0) (hw : 0 ≤ w) (hw' : w < 1) (x : ℝ) :
    ∑ j ∈ range n, digit (bit w ((x + j) / n)) = (⌊x⌋ : ℝ) + ⌊n*w-x⌋ + 1 := by
  simp_rw [digit_eq hw hw']
  rw [sum_add_distrib, sum_add_distrib, rise _ hn, fall n hn, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem variation_period (w x : ℝ) :
    variation w (x + 1) = variation w x + 2 := by
  unfold variation
  rw [floor_add_one, ← sub_sub, floor_sub_one]
  push_cast
  ring

theorem moving (hw : 0 ≤ w) (hw' : w < 1) (n : ℕ) (hn : 0 < n) (x d : ℝ) (j : ℕ)
    (hj : j < 8) :
    loss (signal w x d n j) (signal w x 0 n j) ≤ direction d *
      (variation w ((x + d + j) / n) - variation w ((x + j) / n)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj' : (j : ℝ) < 8 := by exact_mod_cast hj
  have swap (a b : Bool) : loss a b = loss b a := by cases a <;> cases b <;> rfl
  simp only [signal, zero_div, add_zero, mul_one, direction]
  split_ifs with hd
  · rw [one_mul, swap]
    apply changes hw hw' le_rfl _ _ <;> apply div_le_div_of_nonneg_right _ hn'.le <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [neg_one_mul, neg_sub]
  apply changes hw hw' _ _ le_rfl <;> apply div_le_div_of_nonneg_right _ hn'.le <;>
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem moving_sum (hw : 0 ≤ w) (hw' : w < 1) (x d : ℝ) :
    ∑ j ∈ range 8, loss (signal w x d 8 j) (signal w x 0 8 j) ≤
    direction d * (variation (8*w) (x+d) - variation (8*w) x) := by
  refine (sum_le_sum fun j hj ↦ moving hw hw' 8 (by decide) x d j (mem_range.mp hj)).trans_eq ?_
  rw [← mul_sum, sum_sub_distrib, sum_variation _ (by decide), sum_variation _ (by decide)]
  push_cast
  ring

theorem moving_sum_short (hw : 0 ≤ w) (hw' : w < 1) (x d : ℝ) :
    ∑ j ∈ range 8, loss (signal w x d 4 j) (signal w x 0 4 j) ≤
    2 * direction d * (variation (4*w) (x+d) - variation (4*w) x) := by
  refine (sum_le_sum fun j hj ↦ moving hw hw' 4 (by decide) x d j (mem_range.mp hj)).trans_eq ?_
  have he (a : ℝ) : ∑ j ∈ range 8, variation w ((a+j)/↑(4:ℕ)) =
      2 * variation (4*w) a + 14 := by
    rw [show 8 = 4+4 from rfl, sum_range_add]
    have hs (j : ℕ) : (a+↑(4+j : ℕ))/↑(4:ℕ) = (a+j)/↑(4:ℕ)+1 := by push_cast; ring
    simp_rw [hs, variation_period]
    rw [sum_add_distrib, sum_variation _ (by decide), sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [← mul_sum, sum_sub_distrib, he, he]
  ring

end TDCSG.Smoothing.SlowResonance

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated counts of a drifting integer grid
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.SlowResonance

open Int

/-- Minimum integrated count over a displacement of length `D` for closed arcs of
length `W` measured in grid spacings. -/
def curve (W D : ℝ) : ℝ :=
  ⌊W⌋ * D + ⌊D⌋ * fract W + max 0 (fract D + fract W - 1)

/-- Accumulated grid count starting at phase zero. -/
def ramp (W x : ℝ) : ℝ :=
  ⌊W⌋ * x + ⌊x⌋ * fract W + min (fract x) (fract W)

variable {W x y D : ℝ}

private theorem carry (x D : ℝ) :
    (⌊x + D⌋ = ⌊x⌋ + ⌊D⌋ ∧ fract (x + D) = fract x + fract D) ∨
      (⌊x + D⌋ = ⌊x⌋ + ⌊D⌋ + 1 ∧ fract (x + D) = fract x + fract D - 1) := by
  have h : ⌊x⌋ + ⌊D⌋ ≤ ⌊x + D⌋ := by
    rw [le_floor, Int.cast_add]
    exact add_le_add (floor_le x) (floor_le D)
  have h' : ⌊x + D⌋ < ⌊x⌋ + ⌊D⌋ + 2 := by
    rw [floor_lt, Int.cast_add, Int.cast_add, Int.cast_ofNat]
    linarith [lt_floor_add_one x, lt_floor_add_one D]
  rcases eq_or_lt_of_le h with h | h
  · left
    exact ⟨h.symm, by simp only [fract, ← h, Int.cast_add]; ring⟩
  · right
    have he : ⌊x + D⌋ = ⌊x⌋ + ⌊D⌋ + 1 := by omega
    exact ⟨he, by simp only [fract, he, Int.cast_add, Int.cast_one]; ring⟩

/-- The count is smallest when the sweep starts just as the extra hit leaves. -/
theorem curve_le (W x D : ℝ) : curve W D ≤ ramp W (x + D) - ramp W x := by
  have h₁ := fract_lt_one x
  have h₂ := fract_lt_one D
  have h₃ := fract_lt_one W
  have h₄ := fract_nonneg (x + D)
  have h₅ := fract_nonneg D
  have h₇ := fract_lt_one (x + D)
  have h₆ := fract_nonneg W
  unfold curve ramp
  rcases carry x D with ⟨he, hf⟩ | ⟨he, hf⟩ <;>
    simp only [he, Int.cast_add, Int.cast_one, hf] at * <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem curve_eq (W D : ℝ) : curve W D = ramp W (W + D) - ramp W W := by
  have h₁ := fract_lt_one D
  have h₂ := fract_nonneg D
  have h₃ := fract_lt_one (W + D)
  have h₄ := fract_nonneg (W + D)
  unfold curve ramp
  rcases carry W D with ⟨he, hf⟩ | ⟨he, hf⟩ <;>
    simp only [he, Int.cast_add, Int.cast_one, hf, min_self] at * <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

private def integralFloor (x : ℝ) : ℝ := ⌊x⌋ * x - ⌊x⌋ * ((⌊x⌋ : ℝ) + 1) / 2

private theorem support (x : ℝ) (n : ℤ) :
    n * x - n * ((n : ℝ) + 1) / 2 ≤ integralFloor x := by
  unfold integralFloor
  rcases le_or_gt n ⌊x⌋ with h | h
  · have h' : (n : ℝ) = ⌊x⌋ ∨ (n : ℝ) + 1 ≤ ⌊x⌋ := by
      rcases h.eq_or_lt with h | h
      · left; rw [h]
      right
      exact_mod_cast show n + 1 ≤ ⌊x⌋ by omega
    rcases h' with e | e
    · rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (n : ℝ) ≤ ⌊x⌋ by linarith))
      (show 0 ≤ 2*x - ⌊x⌋ - n - 1 by linarith [floor_le x])]
  · have e : (⌊x⌋ : ℝ) + 1 ≤ n := by exact_mod_cast show ⌊x⌋ + 1 ≤ n by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (⌊x⌋ : ℝ) ≤ n by linarith))
      (show 0 ≤ (⌊x⌋ : ℝ) + n + 1 - 2*x by linarith [lt_floor_add_one x])]

private theorem ramp_eq (W x : ℝ) :
    ramp W x = integralFloor x - integralFloor (W - x) + integralFloor W + x := by
  unfold ramp integralFloor
  rcases le_or_gt (fract x) (fract W) with h | h
  · rw [min_eq_left h]
    unfold fract at *
    have he : ⌊W-x⌋ = ⌊W⌋ - ⌊x⌋ := by
      rw [floor_eq_iff, Int.cast_sub]
      constructor <;> linarith [floor_le x, lt_floor_add_one W]
    rw [he, Int.cast_sub]
    ring
  · rw [min_eq_right h.le]
    unfold fract at *
    have he : ⌊W-x⌋ = ⌊W⌋ - ⌊x⌋ - 1 := by
      rw [floor_eq_iff, Int.cast_sub, Int.cast_sub, Int.cast_one]
      constructor <;> linarith [floor_le W, lt_floor_add_one x]
    rw [he, Int.cast_sub, Int.cast_sub, Int.cast_one]
    ring

/-- Left and right bounds use opposite endpoints for the two moving edges. -/
theorem ramp_bounds (W x y : ℝ) :
    (y - x) * ((⌊x⌋ : ℝ) + ⌊W-y⌋ + 1) ≤ ramp W y - ramp W x ∧
    ramp W y - ramp W x ≤ (y - x) * ((⌊y⌋ : ℝ) + ⌊W-x⌋ + 1) := by
  rw [ramp_eq, ramp_eq]
  have h₁ := support y ⌊x⌋
  have h₂ := support (W-x) ⌊W-y⌋
  have h₃ := support x ⌊y⌋
  have h₄ := support (W-y) ⌊W-x⌋
  unfold integralFloor at *
  constructor <;> linarith

end TDCSG.Smoothing.SlowResonance

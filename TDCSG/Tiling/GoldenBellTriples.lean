/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.GoldenLeak

/-! # Both bits occur in each triple of consecutive golden cuts -/

@[expose] public noncomputable section

open TDCSG.Suspension TDCSG.Tiling.GoldenLeak

namespace TDCSG.Tiling.GoldenBell

private def rounded (b : Bool) (x : ℝ) : ℤ :=
  if b then ⌈x⌉ - 1 else ⌊x⌋

private theorem rounded_mono (b : Bool) : Monotone (rounded b) := by
  intro x y h
  cases b
  · exact Int.floor_mono h
  · exact sub_le_sub_right (Int.ceil_mono h) 1

private theorem rounded_add_int (b : Bool) (x : ℝ) (z : ℤ) :
    rounded b (x + z) = rounded b x + z := by
  cases b <;> simp [rounded, Int.floor_add_intCast, Int.ceil_add_intCast]; omega

private theorem count_rounded (b : Bool) (t j : ℕ) :
    count b t j = rounded b ((j : ℝ) * alpha - t * alpha) - ⌊-(t * alpha)⌋ := by
  let x := cut t - cut j
  have he : (j : ℝ) * alpha - t * alpha = x + (⌊-(t * alpha)⌋ - ⌊-(j * alpha)⌋ : ℤ) := by
    simp only [x, cut, Int.fract, Int.cast_sub]
    ring
  have hn (i : ℕ) : 0 ≤ cut i := Int.fract_nonneg _
  have hlt : -1 < x := by dsimp only [x]; linarith [hn t, cut_lt_one j]
  have hgt : x < 1 := by dsimp only [x]; linarith [hn j, cut_lt_one t]
  have hneg : x < 0 ↔ cut t < cut j := sub_neg
  have hzero : x = 0 ↔ t = j := sub_eq_zero.trans cut_injective.eq_iff
  have hf : ⌊x⌋ = if x < 0 then -1 else 0 := by
    split_ifs with hx <;> rw [Int.floor_eq_iff] <;>
      norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_add, neg_add_cancel,
        sub_self, zero_sub] <;> constructor <;> linarith
  have hc : ⌈x⌉ = if x ≤ 0 then 0 else 1 := by
    split_ifs with hx <;> rw [Int.ceil_eq_iff] <;>
      norm_num only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_add, neg_add_cancel,
        sub_self, zero_sub] <;> constructor <;> linarith
  rw [he, rounded_add_int, count]
  cases b
  · simp [rounded, hf, hneg]
    split <;> omega
  · simp only [rounded, ite_true, hc, true_and, ← hneg, ← hzero, le_iff_lt_or_eq]
    split <;> omega

private theorem rounded_step (b : Bool) (x : ℝ) :
    rounded b (x + alpha) - rounded b x = 0 ∨
      rounded b (x + alpha) - rounded b x = 1 := by
  have hl := rounded_mono b (show x ≤ x + alpha by linarith [alpha_mem_Ioo.1])
  have hh := rounded_mono b (show x + alpha ≤ x + (1 : ℤ) by
    push_cast; linarith [alpha_mem_Ioo.2])
  rw [rounded_add_int] at hh
  omega

private theorem word_rounded {n : ℕ} (k : Fin n) (b : Bool) (t : ℕ) :
    (if word n b t k then 1 else 0 : ℤ) =
      rounded b (((k.val : ℝ) + 1) * alpha - t * alpha) -
        rounded b ((k.val : ℝ) * alpha - t * alpha) := by
  unfold word
  simp only [decide_eq_true_eq, count_rounded, sub_sub_sub_cancel_right, Nat.cast_add,
    Nat.cast_one, show ((k.val : ℝ) + 1) * alpha - t * alpha =
      ((k.val : ℝ) * alpha - t * alpha) + alpha by ring]
  have := rounded_step b ((k.val : ℝ) * alpha - t * alpha)
  split <;> omega

private theorem slope_bounds : 1 < 3 * alpha ∧ 3 * alpha < 2 := by
  unfold alpha
  have h := Real.goldenRatio_pos
  constructor
  · rw [mul_one_div, lt_div_iff₀ h]
    linarith [Real.goldenRatio_lt_two]
  · rw [mul_one_div, div_lt_iff₀ h]
    have hs : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    unfold Real.goldenRatio
    linarith

/-- Each group of three consecutive cut indices contains both bits, on either
side of the cuts and at every site of the corresponding words. -/
theorem exists_word_bit {n : ℕ} (k : Fin n) (b e : Bool) (t : ℕ) :
    ∃ j : Fin 3, word n b (t + j.val) k = e := by
  by_contra! h
  let x : ℝ := (↑k.val + 1) * alpha - t * alpha
  have he (j : ℕ) (hj : j < 3) :
      (if e then 0 else 1 : ℤ) = rounded b (x - j * alpha) - rounded b (x - (j + 1) * alpha) := by
    have hj' := h ⟨j, hj⟩
    change word n b (t + j) k ≠ e at hj'
    have hw := word_rounded k b (t + j)
    have hr₁ : (↑k.val + 1) * alpha - (↑(t + j) : ℝ) * alpha = x - j * alpha := by
      dsimp [x]; push_cast; ring
    have hr₂ : (↑k.val : ℝ) * alpha - (↑(t + j) : ℝ) * alpha = x - (j + 1) * alpha := by
      dsimp [x]; push_cast; ring
    rw [hr₁, hr₂] at hw
    cases hw' : word n b (t + j) k <;> cases e <;> simp_all
  have hl := rounded_mono b (show x - 3 * alpha + (1 : ℤ) ≤ x by
    push_cast; linarith [slope_bounds.1])
  have hh := rounded_mono b (show x ≤ x - 3 * alpha + (2 : ℤ) by
    push_cast; linarith [slope_bounds.2])
  rw [rounded_add_int] at hl hh
  have h₀ := he 0 (by decide)
  have h₁ := he 1 (by decide)
  have h₂ := he 2 (by decide)
  norm_num at h₀ h₁ h₂ hl hh
  cases e <;> simp only [ite_false, ite_true, Bool.false_eq_true] at h₀ h₁ h₂ <;> omega

end TDCSG.Tiling.GoldenBell

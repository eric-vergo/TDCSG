/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimShift

/-!
# Centered partial sums of cyclic words
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered

variable {α : Type}

/-- Sum of the scores on a finite record. -/
def total (s : α → ℚ) (w : List α) : ℚ := (w.map s).sum

/-- Average score of the record, with value zero on the empty record. -/
def mean (s : α → ℚ) (w : List α) : ℚ := total s w / w.length

/-- The score after subtracting a fixed mean at every position. -/
def centered (s : α → ℚ) (μ : ℚ) (w : List α) : ℚ := total s w - w.length * μ

/-- All nontrivial prefixes lie strictly above their proportional share of the score. -/
def Positive (s : α → ℚ) (w : List α) : Prop :=
  ∀ i, 0 < i → i < w.length → 0 < centered s (mean s w) (w.take i)

@[simp] theorem total_nil (s : α → ℚ) : total s [] = 0 := rfl

@[simp] theorem total_cons (s : α → ℚ) (a : α) (w : List α) :
    total s (a :: w) = s a + total s w := rfl

@[simp] theorem total_append (s : α → ℚ) (x y : List α) :
    total s (x ++ y) = total s x + total s y := by simp [total]

@[simp] theorem centered_append (s : α → ℚ) (μ : ℚ) (x y : List α) :
    centered s μ (x ++ y) = centered s μ x + centered s μ y := by
  simp only [centered, total_append, List.length_append, Nat.cast_add]
  ring

@[simp] theorem mean_rotate (s : α → ℚ) (x : List α) (k : ℕ) :
    mean s (x.rotate k) = mean s x := by
  simp only [mean, total, List.length_rotate, ((x.rotate_perm k).map s).sum_eq]

theorem mean_mul (s : α → ℚ) (w : List α) : (w.length : ℚ) * mean s w = total s w := by
  cases w with
  | nil => simp
  | cons a w =>
    rw [mean, mul_div_cancel₀]
    exact_mod_cast (Nat.succ_ne_zero w.length)

@[simp] theorem centered_self (s : α → ℚ) (w : List α) : centered s (mean s w) w = 0 := by
  rw [centered, mean_mul, sub_self]

theorem centered_at (s : α → ℚ) (μ ν : ℚ) (w : List α) :
    centered s ν w = centered s μ w + w.length * (μ - ν) := by
  unfold centered
  ring

/-- Cutting at a minimum makes every centered prefix sum nonnegative. -/
theorem exists_nonnegative_rotate (s : α → ℚ) (w : List α) (hw : w ≠ []) :
    ∃ k < w.length, ∀ i, 0 ≤ centered s (mean s (w.rotate k)) ((w.rotate k).take i) := by
  let F (i : ℕ) := centered s (mean s w) (w.take i)
  obtain ⟨k, hk, hmin⟩ := (Finset.range w.length).exists_min_image F
    ⟨0, Finset.mem_range.mpr (List.length_pos_iff.mpr hw)⟩
  have hk' := Finset.mem_range.mp hk
  have hm (j : ℕ) (hj : j ≤ w.length) : F k ≤ F j := by
    rcases hj.lt_or_eq with hj | rfl
    · exact hmin _ (Finset.mem_range.mpr hj)
    · have h0 := hmin 0 (Finset.mem_range.mpr (List.length_pos_iff.mpr hw))
      change centered s (mean s w) (w.take k) ≤ centered s (mean s w) (w.take w.length)
      rw [List.take_length, centered_self]
      simpa [F, centered] using h0
  refine ⟨k, hk', fun i ↦ ?_⟩
  rw [mean_rotate, List.rotate_eq_drop_append_take hk'.le]
  by_cases hi : i ≤ (w.drop k).length
  · rw [List.take_append_of_le_length hi]
    have he : F (k + i) = F k + centered s (mean s w) ((w.drop k).take i) := by
      simp [F, List.take_add]
    simp only [List.length_drop] at hi
    linarith [hm (k + i) (by omega)]
  · rw [List.take_append, List.take_of_length_le (by omega : (w.drop k).length ≤ i),
      List.take_take, centered_append]
    have he : F k + centered s (mean s w) (w.drop k) = 0 := by
      change centered s (mean s w) (w.take k) + _ = _
      rw [← centered_append, List.take_append_drop, centered_self]
    have hj : min (i - (w.drop k).length) k ≤ w.length := (min_le_right _ _).trans hk'.le
    linarith [hm _ hj]

/-- A rotation with all proper nonempty centered prefixes positive is unique as a word. -/
theorem Positive.eq_of_isRotated {s : α → ℚ} {x y : List α}
    (hx : Positive s x) (hy : Positive s y) (h : x.IsRotated y) : x = y := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp h
  rcases eq_or_lt_of_le hk with rfl | hk
  · simp
  by_cases h0 : k = 0
  · simp [h0]
  exfalso
  have ha := hx k (by omega) hk
  have hb := hy (x.length - k) (by omega) (by simp; omega)
  rw [mean_rotate, List.rotate_eq_drop_append_take hk.le, ← List.length_drop,
    List.take_left] at hb
  have hs : centered s (mean s x) (x.take k) + centered s (mean s x) (x.drop k) = 0 := by
    rw [← centered_append, List.take_append_drop, centered_self]
  linarith

end TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PenroseSlice
import all TDCSG.Walls.PenroseSlice

/-!
# Pentagon inequalities for the middle levels
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate Pointwise

namespace TDCSG.Five.Label

theorem norm_le_one_of_cubeSlice_one {w : ℂ} (hw : w ∈ cubeSlice 1) : ‖w‖ ≤ 1 := by
  rw [cubeSlice_one] at hw
  have hs : Set.range dir ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨i, rfl⟩
    simp [Metric.mem_closedBall]
  simpa [Metric.mem_closedBall] using convexHull_min hs (convex_closedBall 0 1) hw

private theorem cubeSlice_three_of_components {w : ℂ}
    (h : ∀ j, -(φ ^ 2 / 2) ≤ (w * conj (dir j)).re) : w ∈ cubeSlice 3 := by
  have hn : (φ : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_pos.ne'
  rw [cubeSlice_three]
  refine Set.mem_smul_set.mpr ⟨w / φ, mem_pentagon_iff.mpr fun i ↦ ?_, mul_div_cancel₀ _ hn⟩
  apply le_of_mul_le_mul_left _ Real.goldenRatio_pos
  have hi := h i
  rw [← mul_div_cancel₀ w hn, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hi
  linarith

theorem cubeSlice_two_of_middle {w : ℂ} (hw : w ∈ cubeSlice 1) (m : Fin 5)
    (h : (w * conj (dir (m + m))).re ≤ (φ - 1) / 2) : w + dir m ^ 2 ∈ cubeSlice 2 := by
  have hh : -(w + dir m ^ 2) ∈ cubeSlice 3 := by
    apply cubeSlice_three_of_components
    intro j
    rw [neg_mul, neg_re, add_mul, add_re, sq (dir m), ← dir_add]
    by_cases he : m + m = j
    · subst j
      linarith [(component_dir_bounds (m + m) (m + m)).2, Real.goldenRatio_sq]
    · have hu := (re_le_norm (w * conj (dir j))).trans (by
        rw [norm_mul, norm_conj, norm_dir, mul_one]
        exact norm_le_one_of_cubeSlice_one hw : ‖w * conj (dir j)‖ ≤ 1)
      linarith [upper_vertex he, Real.goldenRatio_sq]
  simpa [show (5 : ℝ) - 3 = 2 by norm_num] using complement_mem hh

theorem internal_step_two (i : Fin 5) :
    dir i ^ 2 + dir (i + 2) ^ 2 = -(φ : ℂ) * dir ((i + 1) + (i + 1)) := by
  let j := i + 1 + (i + 1)
  have h : dir 2 + dir 3 = -(φ : ℂ) := zeta_sq_add_zeta_cube
  rw [sq, sq, ← dir_add, ← dir_add,
    show i + i = j + 3 by unfold j; fin_cases i <;> rfl,
    show i + 2 + (i + 2) = j + 2 by unfold j; fin_cases i <;> rfl,
    dir_add j, dir_add j, ← mul_add, add_comm (dir 3), h, mul_comm]

theorem internal_step_one (i : Fin 5) :
    dir i ^ 2 + dir (i + 1) ^ 2 = ((φ : ℂ) - 1) * dir (i + i + 1) := by
  let j := i + i + 1
  have h : dir 1 + dir 4 = (φ : ℂ) - 1 := by
    rw [show dir 1 = zeta by simp [dir]]
    exact zeta_add_zeta_pow_four
  rw [sq, sq, ← dir_add, ← dir_add,
    show i + 1 + (i + 1) = j + 1 by unfold j; fin_cases i <;> rfl,
    show i + i = j + 4 by unfold j; fin_cases i <;> rfl,
    dir_add j, dir_add j, ← mul_add, add_comm (dir 4), h, mul_comm]
  rw [show j + 4 + 1 = j by unfold j; fin_cases i <;> rfl]

theorem cubeSlice_three_of_middle {w : ℂ} (hw : w ∈ cubeSlice 1) (i : Fin 5)
    (h : (w * conj (dir ((i + 1) + (i + 1)))).re ≥ (φ - 1) / 2) :
    w + dir i ^ 2 + dir (i + 2) ^ 2 ∈ cubeSlice 3 := by
  rw [add_assoc, internal_step_two]
  apply cubeSlice_three_of_components
  intro j
  rw [add_mul, add_re, mul_assoc, neg_mul, neg_re, mul_re _ (_ * _), ofReal_re,
    ofReal_im, zero_mul, sub_zero]
  by_cases he : i + 1 + (i + 1) = j
  · subst j
    rw [dir_mul_conj_dir, sub_self, dir_zero, one_re]
    linarith [Real.goldenRatio_sq]
  · rw [cubeSlice_one] at hw
    nlinarith [mem_pentagon_iff.mp hw j, mul_le_mul_of_nonneg_left
      (upper_vertex he) Real.goldenRatio_pos.le, Real.goldenRatio_sq]

theorem cubeSlice_three_of_adjacent {w : ℂ} (hw : w ∈ cubeSlice 1) (i : Fin 5) :
    w + dir i ^ 2 + dir (i + 1) ^ 2 ∈ cubeSlice 3 := by
  rw [add_assoc, internal_step_one, ← ofReal_one, ← ofReal_sub]
  apply cubeSlice_three_of_components
  intro j
  rw [add_mul, add_re, mul_assoc, mul_re _ (_ * _), ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [cubeSlice_one] at hw
  nlinarith [mem_pentagon_iff.mp hw j, mul_le_mul_of_nonneg_left
    (component_dir_bounds (i + i + 1) j).1 (sub_pos.mpr Real.one_lt_goldenRatio).le,
    Real.goldenRatio_sq]

end TDCSG.Five.Label

end

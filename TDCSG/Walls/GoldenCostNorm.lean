/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic
import TDCSG.Walls.StarLowerAffine

/-!
# An algebraic lower bound for the cost of a quarter

For an endpoint z reached from zero, the quadratic integer 4 Re(z) - 1
has odd norm. Its conjugate is bounded linearly in the word length.
-/

public section

open Complex
open scoped goldenRatio

namespace TDCSG.Five

open Label

private theorem conjugate_coordinates (a : Label) :
    ∃ A B : ℤ, 2 * (proj a).re = A + B * φ ∧ 2 * (internal a).re = A + B * ψ := by
  refine ⟨2 * a 0 - a 1 - a 4, a 1 + a 4 - a 2 - a 3, ?_, ?_⟩
  · rw [proj_apply, re_sum, Fin.sum_univ_five]
    simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero, dir_zero, one_re,
      show dir 1 = zeta by simp [dir], show dir 2 = zeta ^ 2 from rfl,
      show dir 3 = zeta ^ 3 from rfl, show dir 4 = zeta ^ 4 from rfl,
      re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four]
    push_cast
    ring
  · change 2 * (∑ i, (a i : ℂ) * dir i ^ 2).re = _
    rw [re_sum, Fin.sum_univ_five, ← Real.one_sub_goldenConj]
    simp only [sq, ← dir_add,
      show (0 + 0 : Fin 5) = 0 from rfl, show (1 + 1 : Fin 5) = 2 from rfl,
      show (2 + 2 : Fin 5) = 4 from rfl, show (3 + 3 : Fin 5) = 1 from rfl,
      show (4 + 4 : Fin 5) = 3 from rfl]
    simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero, dir_zero, one_re,
      show dir 1 = zeta by simp [dir], show dir 2 = zeta ^ 2 from rfl,
      show dir 3 = zeta ^ 3 from rfl, show dir 4 = zeta ^ 4 from rfl,
      re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four]
    push_cast
    ring

private theorem odd_norm (a : Label) :
    1 ≤ |4 * (proj a).re - 1| * |4 * (internal a).re - 1| := by
  obtain ⟨A, B, hA, hB⟩ := conjugate_coordinates a
  let k : ℤ := 2 * A ^ 2 - 2 * A + (2 * A - 1) * B - 2 * B ^ 2
  have he : (4 * (proj a).re - 1) * (4 * (internal a).re - 1) = (2 * k + 1 : ℤ) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, hA, mul_assoc, hB]
    unfold k
    push_cast
    linear_combination (2 * A - 1) * 2 * B * Real.goldenRatio_add_goldenConj +
      4 * B ^ 2 * Real.goldenRatio_mul_goldenConj
  rw [← abs_mul, he]
  have hk : 1 ≤ |2 * k + 1| := by
    rcases le_total 0 (2 * k + 1) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega
  exact_mod_cast hk

/-- The empty word attains equality. No radius allows an exact hit. -/
theorem goldenCost_norm (r : ℝ) (w : List Letter) :
    1 ≤ 4 * dist (applyWord 5 r w 0) (1 / 4) * (8 * w.length + 1) := by
  obtain ⟨v, hv, -, he⟩ := exists_short_globalWord r w 0
  obtain ⟨d, a, _, hg, -, hb⟩ := globalWord_affine_bound v
  rw [hg, mul_zero, zero_add] at he
  rw [← he]
  refine (odd_norm a).trans (mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity))
  · rw [dist_eq_norm, show 4 * (proj a).re - 1 = 4 * (proj a - 1 / 4).re by
      norm_num; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) (by norm_num)
  · have hh : longChord ≤ 2 := by nlinarith [longChord_sq, Real.goldenRatio_lt_two]
    have hi : |(internal a).re| ≤ 2 * w.length :=
      (abs_re_le_norm _).trans (hb.trans
        (mul_le_mul hh (by exact_mod_cast hv) (by positivity) (by norm_num)))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_one]
    linarith

/-- A fixed positive lower bound on the product of length and tolerance,
up to and including tolerance one quarter for the open target ball. -/
theorem goldenCost_lower_of_lt {r ε : ℝ} (hs : ε ≤ 1 / 4)
    {w : List Letter} (hw : dist (applyWord 5 r w 0) (1 / 4) < ε) :
    1 / 36 ≤ ε * w.length := by
  have h := (goldenCost_norm r w).trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hw (by norm_num)) (by positivity))
  have hl : 1 ≤ (w.length : ℝ) := by
    by_contra! ht
    have he : w.length = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast ht))
    rw [he, Nat.cast_zero] at h
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hl (dist_nonneg.trans hw.le)]

end TDCSG.Five

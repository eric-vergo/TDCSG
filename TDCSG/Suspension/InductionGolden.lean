/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Induction
public import TDCSG.Suspension.Torus
import Mathlib.Tactic.FieldSimp

/-!
# Golden induction

Both slopes induce the inverse golden rotation. Three inductions give that same
orientation at scales `alpha ^ 3` and `beta * alpha ^ 2`. The re-marked switch
is `(1 + alpha) / 2` in both coordinates, after one preliminary shift in order ten.
At equal step counts the letter clocks separate by more than `n - 3`.
-/

@[expose] public section

namespace TDCSG.Suspension

open scoped goldenRatio

theorem alpha_eq_sub_one : alpha = φ - 1 := by
  unfold alpha
  rw [div_eq_iff Real.goldenRatio_ne_zero]
  linear_combination -Real.goldenRatio_sq

theorem alpha_digit : Digit 1 alpha alpha := by
  refine ⟨one_pos, alpha_mem_Ioo, alpha_mem_Ioo, ?_⟩
  rw [Nat.cast_one, alpha_eq_sub_one]
  linear_combination Real.goldenRatio_sq

theorem beta_digit : Digit 3 beta alpha := by
  refine ⟨by decide, beta_mem_Ioo, alpha_mem_Ioo, ?_⟩
  rw [alpha_eq_sub_one, beta]
  have := Real.goldenRatio_pos
  push_cast
  field_simp
  ring

/-- Each cubic contraction in the golden tail reverses the sign of the rotation. -/
theorem alpha_cubic : Induces alpha (alpha ^ 3) (-alpha) := by
  rw [pow_succ, sq]
  exact (alpha_digit.induces.trans alpha_digit.induces_neg).trans alpha_digit.induces

theorem beta_three : Induces beta (beta * alpha ^ 2) (-alpha) := by
  rw [sq, ← mul_assoc]
  exact (beta_digit.induces.trans alpha_digit.induces_neg).trans alpha_digit.induces

/-- The original switch already lies in the cubic interval. -/
theorem alpha_switch :
    (1 - alpha) / 2 = alpha ^ 3 * ((1 + alpha) / 2) := by
  have h := alpha_digit.eq
  rw [Nat.cast_one] at h
  linear_combination -(alpha ^ 2 + 1) / 2 * h

/-- In order ten the switch occurs one step above the base of the threefold tower. -/
theorem beta_switch :
    (1 - beta) / 2 = beta + beta * alpha ^ 2 * ((1 + alpha) / 2) := by
  have h := alpha_digit.eq
  have g := beta_digit.eq
  push_cast at h g
  linear_combination -beta * alpha / 2 * h - 1 / 2 * g

/-- Equal numbers of chord steps force unbounded separation in letter time. -/
theorem clock_gap {x y : ℝ} (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1) (n : ℕ) :
    (n : ℝ) - 3 < clock 5 1 alpha x n - clock 4 2 beta y n := by
  have hl := (abs_lt.mp (clock_discrepancy 5 alpha (by norm_num : (0 : ℝ) < 1) hx n)).1
  have hu := (abs_lt.mp (clock_discrepancy 4 beta (by norm_num : (0 : ℝ) < 2) hy n)).2
  have h : (1 : ℝ) / 2 < alpha := by
    rw [alpha, lt_div_iff₀ Real.goldenRatio_pos]
    linarith [Real.goldenRatio_lt_two]
  have h' : 2 * beta < alpha := by
    have hg := alpha_digit.eq
    rw [Nat.cast_one] at hg
    have hb := beta_digit.eq
    push_cast at hb
    nlinarith [mul_pos (sub_pos.mpr h) beta_mem_Ioo.1, alpha_add_five_beta]
  linarith [mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg (α := ℝ) n)]

end TDCSG.Suspension

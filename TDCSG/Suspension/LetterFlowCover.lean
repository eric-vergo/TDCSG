/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.LetterFlow
public import TDCSG.Suspension.Obstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The letter clocks under the five-sheeted covering
-/

@[expose] public section

namespace TDCSG.Suspension

private theorem mean_five_pos : 0 < 5 + alpha := by linarith [alpha_mem_Ioo.1]

private theorem mean_ten_pos : 0 < 4 + 2 * beta := by linarith [beta_mem_Ioo.1]

theorem cover_letterFlow (t : ℝ) (p : Torus) :
    cover (letterFlow 4 2 beta t p) =
      letterFlow 5 1 alpha (t * (5 + alpha) / (4 + 2 * beta)) (cover p) := by
  rw [letterFlow, cover_flow, letterFlow, one_mul]
  congr 1
  have := mean_five_pos
  have := mean_ten_pos
  field_simp

/-- The section correction uses half-open representatives. -/
theorem cover_letterSection (x : ℝ) :
    cover (letterSection 4 2 beta x) =
      letterFlow 5 1 alpha (project x - 2 * x * (5 + alpha) / (4 + 2 * beta))
        (letterSection 5 1 alpha (project x)) := by
  rw [letterSection, cover_letterFlow, cover_section, letterSection, ← letterFlow_add]
  congr 1
  ring

/-- A candidate vertical row is uniquely determined over the rationals. -/
theorem letter_ratio :
    19 * (4 + 2 * beta) = (6 + 34 * beta) * (5 + alpha) := by
  have ha : alpha ^ 2 + alpha = 1 := by
    rw [alpha_eq_sub_one]
    linear_combination Real.goldenRatio_sq
  linear_combination (34 / 5) * ha + (38 / 5 - 34 / 5 * (5 + alpha)) * alpha_add_five_beta

private theorem no_row (c d : ℤ) :
    (c * beta + d) * (5 + alpha) ≠ 4 + 2 * beta := by
  intro h
  have he : ((19 * c - 34 : ℤ) : ℝ) * beta = ((6 - 19 * d : ℤ) : ℝ) := by
    apply mul_right_cancel₀ mean_five_pos.ne'
    push_cast
    linear_combination 19 * h + letter_ratio
  exact (beta_irrational.intCast_mul (by omega : 19 * c - 34 ≠ 0)).ne_int _ he

private theorem real_slope_zero {m : ℝ} (h : ∀ t : ℝ, (↑(t * m) : Circle) = 0) : m = 0 := by
  by_contra hm
  have he := h ((1 / 2) / m)
  rw [div_mul_cancel₀ _ hm, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)] at he
  norm_num at he

/-- No integral bottom row can even match the second coordinate along the zero orbit. -/
theorem no_letter_row :
    ¬ ∃ (c d : ℤ), ∀ t : ℝ, c • (letterFlow 4 2 beta t 0).1 +
      d • (letterFlow 4 2 beta t 0).2 = (letterFlow 5 1 alpha t 0).2 := by
  rintro ⟨c, d, h⟩
  apply no_row c d
  have hs : (c * beta + d) / (4 + 2 * beta) - 1 / (5 + alpha) = 0 := by
    apply real_slope_zero
    intro t
    have ht := h t
    simp only [letterFlow, flow, Prod.fst_zero, Prod.snd_zero, zero_add,
      ← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul, one_mul] at ht
    rw [← sub_eq_zero, ← AddCircle.coe_sub] at ht
    convert ht using 2
    ring
  simpa using (div_eq_div_iff mean_ten_pos.ne' mean_five_pos.ne').mp (sub_eq_zero.mp hs)

theorem not_cover_letterFlow_same_time :
    ¬ ∀ t p, cover (letterFlow 4 2 beta t p) = letterFlow 5 1 alpha t (cover p) := by
  intro h
  apply no_letter_row
  refine ⟨0, 1, fun t => ?_⟩
  simpa [cover, letterFlow, flow] using congrArg Prod.snd (h t 0)

end TDCSG.Suspension

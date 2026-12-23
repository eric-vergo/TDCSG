/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSG.CriticalRadius.Five.Levels

/-!
# No good levels from the critical radius on

The good levels of `TDCSG.Five.IsGoodLevel` exist for every radius below `√(3 + φ)`
(`TDCSG.Five.exists_isGoodLevel`). From this radius on there are none: the strip that the lines of a
good level have to miss is then at least as wide as the distance of the lines.
-/

open scoped goldenRatio

namespace TDCSGExamples

/-- From the critical radius on no level is good, whatever the window centre. -/
theorem not_isGoodLevel {r : ℝ} (hr : √(3 + φ) ≤ r) (x : ℂ) (j : Fin 5) (m : ℤ) :
    ¬ TDCSG.Five.IsGoodLevel r x j m := by
  intro h
  have hφ := Real.goldenRatio_pos
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have hr2 : 3 + φ ≤ r ^ 2 := (Real.sqrt_le_left hr0).1 hr
  have hL : 0 < φ - 1 / 2 := by linarith [Real.one_lt_goldenRatio]
  set c := (1 + φ / 2) * m + (1 / 2 - (x * (starRingEnd ℂ) (TDCSG.Five.dir j)).re)
  have h₁ := h (-round (c / (φ - 1 / 2)))
  have h₂ := mul_le_mul_of_nonneg_left (abs_sub_round (c / (φ - 1 / 2))) hL.le
  rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL, mul_sub, mul_div_cancel₀ _ hL.ne'] at h₂
  push_cast at h₁
  rw [mul_neg, ← sub_eq_add_neg] at h₁
  linarith

end TDCSGExamples

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.OuterEntry

/-!
# Exact levels for opposite logistic turns

When the two letter-weighted potentials have equal logarithmic prefactors,
the difference of logarithms reduces exactly to a shifted exponential level.
-/

@[expose] public noncomputable section

open Real

namespace TDCSG.Smoothing.OuterEntry

variable {A B ε R d α β x y : ℝ}

/-- The corresponding logistic sublevel is determined by a single exponential difference. -/
theorem log_sub_le_iff (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    log (1 + ε * A) - log (1 + ε * B) ≤ log (1 + ε) ↔ A - (1 + ε) * B ≤ 1 := by
  have hp : 0 < 1 + ε * A := by positivity
  have hq : 0 < 1 + ε * B := by positivity
  have hr : 0 < 1 + ε := by positivity
  rw [← log_div hp.ne' hq.ne', log_le_log_iff (div_pos hp hq) hr, div_le_iff₀ hq]
  have he : 1 + ε * A - (1 + ε) * (1 + ε * B) = ε * (A - (1 + ε) * B - 1) := by ring
  rw [← sub_nonpos, he]
  constructor
  · intro h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hε)
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr h)

/-- The equality case gives the full logistic level, including both reflected ordinates. -/
theorem log_sub_eq_iff (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε) :
    log (1 + ε * A) - log (1 + ε * B) = log (1 + ε) ↔ A - (1 + ε) * B = 1 := by
  have hp : 0 < 1 + ε * A := by positivity
  have hq : 0 < 1 + ε * B := by positivity
  have hr : 0 < 1 + ε := by positivity
  rw [← log_div hp.ne' hq.ne', log_injOn_pos.eq_iff (div_pos hp hq) hr, div_eq_iff hq.ne']
  have he : 1 + ε * A - (1 + ε) * (1 + ε * B) = ε * (A - (1 + ε) * B - 1) := by ring
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hε.ne', sub_eq_zero]

/-- A finite opposite logistic level equals an exponential level with a shifted fast gap. -/
theorem logistic_level_iff (hβ : β ≠ 0) (hε : 0 < ε) :
    log (1 + ε * exp (α * (R ^ 2 - (x ^ 2 + y ^ 2)))) -
      log (1 + ε * exp (β * ((R - 1) ^ 2 + d - ((x - 1) ^ 2 + y ^ 2)))) =
      log (1 + ε) ↔ SignedCap.level R (d + log (1 + ε) / β) α β x y := by
  rw [log_sub_eq_iff (exp_pos _).le (exp_pos _).le hε, SignedCap.level]
  have he :
      β * ((R - 1) ^ 2 + (d + log (1 + ε) / β) - ((x - 1) ^ 2 + y ^ 2)) =
      log (1 + ε) + β * ((R - 1) ^ 2 + d - ((x - 1) ^ 2 + y ^ 2)) := by
    field_simp
    ring
  rw [he, exp_add, exp_log (by positivity)]

end TDCSG.Smoothing.OuterEntry

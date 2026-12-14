/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassificationSeries
public import TDCSG.Continuation.ClockClassificationData

/-!
# Arithmetic classification of normalized reciprocal clocks

See `complete_iff` for arbitrary positive alternating clocks and
`reciprocal_coprime_iff`, `reciprocal_complete_iff`, `ReciprocalTable.product_iff`
for the sine test. The extra factor in `twelve_extension` has an explicit
vertical progression of zeros. Comparison with Mathlib's L-functions is
a separate import.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

open Real PeriodicSeries

/-- The entire zero set of the finite correction. These points may also
be zeros of the primitive factor. -/
theorem correction_zero_iff (s : ℂ) : correction s = 0 ↔
    ∃ k : ℤ, s = 1 / 2 + (2 * k + 1) * π * Complex.I / (Real.log 3 : ℂ) := by
  have hl : (Real.log 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hd : (3 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have he : Complex.exp ((Real.log 3 : ℂ) / 2 + π * Complex.I) = -↑(√3 : ℝ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    congr 1
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, ← Real.log_sqrt (by norm_num),
      ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have he' : correction s = 0 ↔ (3 : ℂ) ^ s = -↑(√3 : ℝ) := by
    rw [correction, Complex.cpow_neg, ← div_eq_mul_inv, ← neg_eq_iff_add_eq_zero,
      eq_div_iff hd]
    constructor <;> intro h <;> linear_combination -h
  rw [he', Complex.cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), ← he,
    Complex.exp_eq_exp_iff_exists_int, ← Complex.ofReal_ofNat 3,
    ← Complex.ofReal_log (by norm_num)]
  apply exists_congr
  intro k
  conv_rhs => rw [← sub_eq_iff_eq_add', eq_div_iff hl]
  constructor <;> intro h <;> linear_combination h

theorem correction_ne_zero {s : ℂ} (hs : s.re ≠ 1 / 2) : correction s ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := (correction_zero_iff s).mp h
  apply hs
  rw [div_eq_mul_inv _ (Real.log 3 : ℂ), ← Complex.ofReal_inv]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
  norm_num

/-- The extra zeros persist in the continued series, without any assumption
on the zeros of its conductor-four factor. -/
theorem twelve_zero (k : ℤ) :
    extension 12 (fun n ↦ (twelve n : ℂ))
      (1 / 2 + (2 * k + 1) * π * Complex.I / (Real.log 3 : ℂ)) = 0 := by
  rw [twelve_extension, (correction_zero_iff _).mpr ⟨k, rfl⟩, zero_mul]

end

end TDCSG.Continuation.ReciprocalGrid

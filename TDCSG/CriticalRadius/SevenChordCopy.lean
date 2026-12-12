/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedChordCopy
public import TDCSG.CriticalRadius.SevenClosePair

/-!
# An algebraic chord from the order-seven close pair

The certified close pair scales an order-seven algebraic chord into radius `1.62361`
and then into radius `1.623576492`. The resulting algebraic slice walk gives an upper
bound for the critical radius.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

/-- The order-seven close pair transports an algebraic chord when its scaled disk fits
within the available radius margin. -/
private theorem hasAlgebraicChord_of_closePair {R r : ℝ} (hR : 0 ≤ R)
    (hmargin : (1 + R) * (0.000000665 / 1.5636) ≤ r / 2 - 0.81178713)
    (hmodel : HasAlgebraicChord 7 R) : HasAlgebraicChord 7 r := by
  obtain ⟨w, v, hw, hv, hvalidw, hvalidv, hd, hgap⟩ := exists_close_folded_words
  have hsep : 0 < ‖ζ - ζ ^ 6‖ :=
    (by norm_num : (0 : ℝ) < 1.5636).trans_le zeta_sub_zeta_pow_six_norm_lower_strong
  have hparts : ζ ^ 1 ≠ ζ ^ 6 := by
    simpa only [pow_one] using sub_ne_zero.mp (norm_pos_iff.mp hsep)
  have hrot : ζ ^ 6 = ζ ^ 1 * ζ ^ 5 := by
    rw [pow_one, ← pow_succ']
  have horder : ζ ^ 7 = 1 := FoldedWalk.zeta_pow_order (by decide)
  have hpow : (ζ ^ 5) ^ 4 = Letter.factor 7 .a := by
    rw [← pow_mul, show 5 * 4 = 7 * 2 + 6 by decide, pow_add, pow_mul, horder,
      one_pow, one_mul, ← Coeffs.conj_zeta, ← FoldedWalk.conj_factor_a, conj_conj]
  refine LocalCopy.hasAlgebraicChord_of_close_folded_words (by decide) hw hv hvalidw
    (by simpa only [pow_one] using hvalidv) hrot hpow hparts hmodel
    (by simpa only [pow_one] using norm_pos_iff.mp hd) ?_
  simp only [pow_one]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hmargin
  refine (div_le_div_of_nonneg_right hgap hsep.le).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    zeta_sub_zeta_pow_six_norm_lower_strong

/-- The order-seven close pair gives an algebraic chord at radius `1.623576492`. -/
theorem hasAlgebraicChord_closePair : HasAlgebraicChord 7 1.623576492 := by
  have hmodel : HasAlgebraicChord 7 1.62361 :=
    hasAlgebraicChord_of_closePair (R := 29) (by norm_num) (by norm_num)
      (hasAlgebraicChord_twentyNine_of_seven_le le_rfl)
  exact hasAlgebraicChord_of_closePair (by norm_num) (by norm_num) hmodel

/-- There is an order-seven algebraic slice walk at radius `1.623576492`. -/
theorem hasAlgebraicSliceWalk_closePair : HasAlgebraicSliceWalk 7 1.623576492 :=
  hasAlgebraicChord_closePair.hasAlgebraicSliceWalk

/-- The order-seven algebraic slice walk gives an upper bound for the critical radius. -/
theorem criticalRadius_le_chordCopy : criticalRadius 7 ≤ 1.623576492 :=
  criticalRadius_le hasAlgebraicSliceWalk_closePair.infinite_GG

end TDCSG.Seven

end

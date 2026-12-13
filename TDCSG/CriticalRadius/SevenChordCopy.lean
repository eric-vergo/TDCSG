/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetOrders
public import TDCSG.CriticalRadius.FoldedChordCopy
public import TDCSG.CriticalRadius.SevenClosePair

import TDCSG.CriticalRadius.DenseCosetCopy

/-!
# An algebraic chord and a dense coset walk from the order-seven close pair

The certified close pair transports both an order-seven algebraic chord and a dense
coset walk to radius `1.62361` and then to radius `1.623576492`. The resulting
algebraic slice walk gives an upper bound for the critical radius.
-/

@[expose] public section

open Complex Equiv
open scoped ComplexConjugate

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

/-- The certified close pair implements the right generator on a scaled disk. -/
theorem exists_algebraic_scaled_right_of_closePair {R r : ℝ} (hR : 0 ≤ R)
    (hmargin : (1 + R) * (0.000000665 / 1.5636) ≤ r / 2 - 0.81178713) :
    ∃ (C : ℂ) (g : Perm ℂ), C ≠ 0 ∧ IsAlgebraic ℚ C ∧ g ∈ GG 7 7 r r ∧
      ∀ z ∈ rightDisk R, g (C * z) = C * permB 7 R z := by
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
  refine LocalCopy.exists_algebraic_scaled_right_of_close_folded_words (by decide) hw hv hvalidw
    (by simpa only [pow_one] using hvalidv) hrot hpow hparts
    (by simpa only [pow_one] using norm_pos_iff.mp hd) ?_
  simp only [pow_one]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hmargin
  refine (div_le_div_of_nonneg_right hgap hsep.le).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    zeta_sub_zeta_pow_six_norm_lower_strong

private theorem hasAlgebraicChord_of_closePair {R r : ℝ} (hR : 0 ≤ R)
    (hmargin : (1 + R) * (0.000000665 / 1.5636) ≤ r / 2 - 0.81178713)
    (hmodel : HasAlgebraicChord 7 R) : HasAlgebraicChord 7 r := by
  obtain ⟨C, g, hC, hCa, hg, himpl⟩ := exists_algebraic_scaled_right_of_closePair hR hmargin
  exact hmodel.of_scaled_right hC hCa hg himpl

private theorem hasDenseCosetWalk_of_closePair {R r : ℝ} (hR : 0 ≤ R)
    (hmargin : (1 + R) * (0.000000665 / 1.5636) ≤ r / 2 - 0.81178713)
    (hmodel : HasDenseCosetWalk 7 R) : HasDenseCosetWalk 7 r := by
  obtain ⟨C, g, hC, _, hg, himpl⟩ := exists_algebraic_scaled_right_of_closePair hR hmargin
  exact hmodel.of_scaled_right hC hg himpl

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

/-- The order-seven close pair gives a dense coset walk at radius `1.623576492`. -/
theorem hasDenseCosetWalk_closePair : HasDenseCosetWalk 7 1.623576492 := by
  have hmodel : HasDenseCosetWalk 7 1.62361 :=
    hasDenseCosetWalk_of_closePair (R := 13) (by norm_num) (by norm_num)
      (hasDenseCosetWalk_thirteen_of_four_lt_totient (by decide))
  exact hasDenseCosetWalk_of_closePair (by norm_num) (by norm_num) hmodel

/-- The original order-seven candidate admits a dense coset walk. -/
theorem hasDenseCosetWalk_candidate : HasDenseCosetWalk 7 candidate := by
  exact hasDenseCosetWalk_closePair.mono
    ((by norm_num : (1.623576492 : ℝ) ≤ 1.6235766).trans candidate_bounds.1.le)

end TDCSG.Seven

end

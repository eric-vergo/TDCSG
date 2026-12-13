/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SevenChordCopy
import TDCSG.CriticalRadius.DenseCosetCopy
import TDCSG.CriticalRadius.DenseCosetInterior

/-!
# Centering the order-seven folded pair

The certificate gives three conclusions.
* The pair implements a nonzero algebraic scaled right turn from model radius
  `1.623576492` at physical radius `1.623576155885`.
* At that physical radius there is both an algebraic chord and a dense coset walk.
* `criticalRadius 7 ≤ 1.623576155885`.
-/

@[expose] public section

open Complex Equiv
open scoped ComplexConjugate

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7
local notation "β" => ((0.000000424624793969362 : ℂ) * I)

private theorem center_fit {d : ℂ} (hd : ‖d - (ζ ^ 1 - ζ ^ 6) * β‖ ≤ 0.000000000000295) :
    let c := d / (ζ ^ 1 - ζ ^ 6)
    ∀ x : ℂ, ‖x - c‖ ≤ 1.623576492 * ‖c‖ → ‖x - β‖ ≤ 1.623576155885 / 2 - 0.811787388531 := by
  intro c x hx
  have hsep : 1.5636 ≤ ‖ζ ^ 1 - ζ ^ 6‖ := by
    rw [pow_one]
    exact zeta_sub_zeta_pow_six_norm_lower_strong
  have hpos : 0 < ‖ζ ^ 1 - ζ ^ 6‖ := lt_of_lt_of_le (by norm_num) hsep
  have hcb : ‖c - β‖ ≤ 0.00000000000019 := by
    rw [show c - β = (d - (ζ ^ 1 - ζ ^ 6) * β) / (ζ ^ 1 - ζ ^ 6) by
      rw [sub_div, mul_div_cancel_left₀ _ (norm_pos_iff.mp hpos)], norm_div, div_le_iff₀ hpos]
    linarith only [hsep, hd]
  have hb : ‖β‖ = 0.000000424624793969362 := by norm_num [norm_mul]
  have hc := (norm_le_norm_sub_add c β).trans (add_le_add hcb hb.le)
  refine (norm_sub_le_norm_sub_add_norm_sub x c β).trans ?_
  linarith only [hx, hc, hcb]

/-- Centering the two words at an approximation to their common fixed point gives
an algebraic scaled copy of the right turn on the whole model disk. -/
theorem exists_algebraic_scaled_right_shiftedPair :
    ∃ (C : ℂ) (g : Perm ℂ), C ≠ 0 ∧ IsAlgebraic ℚ C ∧
      g ∈ GG 7 7 1.623576155885 1.623576155885 ∧
      ∀ z ∈ rightDisk 1.623576492, g (C * z) = C * permB 7 1.623576492 z := by
  obtain ⟨w, v, hw, hv, hvalidw, hvalidv, hd, hres⟩ := exists_shifted_folded_words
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
  exact LocalCopy.exists_algebraic_scaled_right_of_shifted_words (by decide) hw hv
    hvalidw hvalidv hrot hpow hparts hd (center_fit hres)

/-- The shifted copy transports the order-seven algebraic chord. -/
theorem hasAlgebraicChord_shiftedPair : HasAlgebraicChord 7 1.623576155885 := by
  obtain ⟨C, g, hC, ha, hg, h⟩ := exists_algebraic_scaled_right_shiftedPair
  exact hasAlgebraicChord_closePair.of_scaled_right hC ha hg h

/-- The transported chord supports an algebraic slice walk. -/
theorem hasAlgebraicSliceWalk_shiftedPair : HasAlgebraicSliceWalk 7 1.623576155885 :=
  hasAlgebraicChord_shiftedPair.hasAlgebraicSliceWalk

/-- The same copy transports an order-seven dense coset walk. -/
theorem hasDenseCosetWalk_shiftedPair : HasDenseCosetWalk 7 1.623576155885 := by
  obtain ⟨C, g, hC, _, hg, h⟩ := exists_algebraic_scaled_right_shiftedPair
  exact hasDenseCosetWalk_closePair.of_scaled_right hC hg h

/-- An upper bound from shifted prefixes of the two folded words. -/
theorem criticalRadius_le_shiftedPair : criticalRadius 7 ≤ 1.623576155885 :=
  criticalRadius_le hasAlgebraicSliceWalk_shiftedPair.infinite_GG

/-- The closure of one physical orbit contains a ball of points with infinite orbits. -/
theorem exists_ball_subset_closure_orbit_shiftedPair :
    ∃ p x : ℂ, ∃ ε > 0, Metric.ball x ε ⊆ closure (orbit 7 7 1.623576155885 1.623576155885 p) ∧
      ∀ y ∈ Metric.ball x ε, (orbit 7 7 1.623576155885 1.623576155885 y).Infinite :=
  hasDenseCosetWalk_shiftedPair.exists_ball_subset_closure_orbit

/-- A scaled right turn at the critical radius from any model at or above the
certificate radius would imply algebraicity. The scale need only be nonzero. -/
theorem isAlgebraic_criticalRadius_of_scaled_right_shiftedPair {R : ℝ} {C : ℂ} {g : Perm ℂ}
    (hR : 1.623576155885 ≤ R) (hC : C ≠ 0)
    (hg : g ∈ GG 7 7 (criticalRadius 7) (criticalRadius 7))
    (himpl : ∀ z ∈ rightDisk R, g (C * z) = C * permB 7 R z) :
    IsAlgebraic ℚ (criticalRadius 7) :=
  ((hasDenseCosetWalk_shiftedPair.mono hR).of_scaled_right hC hg himpl).isAlgebraic_criticalRadius

end TDCSG.Seven

end

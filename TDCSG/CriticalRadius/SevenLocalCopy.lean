/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LocalCopy
public import TDCSG.CriticalRadius.SevenUpper

/-!
# The order-seven close-pair criterion

The known infinite orbit at the order-seven candidate radius can be scaled into the group
at radius `1.6235766` using two sufficiently close folded endpoints.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)

/-- The close-pair radius is strictly below the order-seven candidate. -/
theorem candidate_bounds : 1.6235766 < candidate ∧ candidate < 1.63 := by
  have ht := Coeffs.theta_bounds
  have hθ : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1.246979603717467).trans ht.1.le
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.246979603717467) ht.1.le 2
  have hhi := pow_le_pow_left₀ hθ ht.2.le 2
  have hc : 0 ≤ candidate := Real.sqrt_nonneg _
  refine ⟨(sq_lt_sq₀ (by norm_num) hc).1 ?_, (sq_lt_sq₀ hc (by norm_num)).1 ?_⟩
  · nlinarith only [hlo, ht.2, candidate_four_sq]
  · nlinarith only [hhi, ht.1, candidate_four_sq]

/-- The two rotation factors used for the order-seven close pair are separated by at
least `1.5636`. -/
theorem zeta_sub_zeta_pow_six_norm_lower_strong : 1.5636 ≤ ‖ζ - ζ ^ 6‖ := by
  have hz : ‖ζ‖ = 1 := Letter.norm_factor 7 .aInv
  have him := Complex.sq_norm_sub_sq_re ζ
  rw [hz, Coeffs.zeta_re] at him
  have hsq : ‖ζ - ζ ^ 6‖ ^ 2 = 4 - θ ^ 2 := by
    rw [← Coeffs.conj_zeta, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, conj_re, conj_im, sub_self, zero_mul, zero_add]
    nlinarith only [him]
  have ht := Coeffs.theta_bounds
  have hθ : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1.246979603717467).trans ht.1.le
  have ht₂ := pow_le_pow_left₀ hθ ht.2.le 2
  exact ((sq_lt_sq₀ (by norm_num) (norm_nonneg _)).1
    (by nlinarith only [hsq, ht₂])).le

/-- The separation of the two rotation factors used in the close-pair criterion. -/
theorem zeta_sub_zeta_pow_six_norm_lower : 1.55 ≤ ‖ζ - ζ ^ 6‖ := by
  exact (by norm_num : (1.55 : ℝ) ≤ 1.5636).trans zeta_sub_zeta_pow_six_norm_lower_strong

/-- A pair of valid even words with a small nonzero endpoint separation proves infinitude
strictly below the candidate radius. -/
theorem infinite_GG_of_close_folded_words (w v : List ℕ)
    (hw : Even w.length) (hv : Even v.length)
    (hvalidw : FoldedWalk.WordValid 7 0.81178713 w (ζ ^ 6 / 2))
    (hvalidv : FoldedWalk.WordValid 7 0.81178713 v (ζ / 2)) :
    let d := ‖FoldedWalk.word 7 w (ζ ^ 6 / 2) - FoldedWalk.word 7 v (ζ / 2)‖
    0 < d → d ≤ 0.000000665 → Infinite (GG 7 7 1.6235766 1.6235766) := by
  intro d hd hgap
  have hsep : 0 < ‖ζ - ζ ^ 6‖ :=
    (by norm_num : (0 : ℝ) < 1.55).trans_le zeta_sub_zeta_pow_six_norm_lower
  have hparts : ζ ^ 1 ≠ ζ ^ 6 := by
    simpa only [pow_one] using sub_ne_zero.mp (norm_pos_iff.mp hsep)
  have hrot : ζ ^ 6 = ζ ^ 1 * ζ ^ 5 := by
    rw [pow_one, ← pow_succ']
  have horder : ζ ^ 7 = 1 := FoldedWalk.zeta_pow_order (by decide)
  have hpow : (ζ ^ 5) ^ 4 = Letter.factor 7 .a := by
    have hcancel : Letter.factor 7 .a * ζ = 1 := by
      simpa only [pow_one] using FoldedWalk.factor_pow_mul_zeta_pow 7 1
    have hζ : ζ ≠ 0 :=
      fun h ↦ by simp only [h, mul_zero, zero_ne_one] at hcancel
    apply mul_right_cancel₀ hζ
    rw [hcancel, ← pow_mul, show 5 * 4 = 7 * 2 + 6 by decide, pow_add, pow_mul,
      horder, one_pow, one_mul, ← pow_succ, horder]
  refine LocalCopy.infinite_GG_of_close_folded_words (r := 1.6235766) (by decide) hw hv hvalidw
    (by simpa only [pow_one] using hvalidv) hrot hpow hparts infinite_orbit_candidate
    (by simpa only [pow_one] using norm_pos_iff.mp hd) ?_
  simp only [pow_one]
  change (1 + candidate) * (d / ‖ζ - ζ ^ 6‖) ≤ _
  have hc : d / ‖ζ - ζ ^ 6‖ ≤ 0.00000043 := by
    apply (div_le_iff₀ hsep).2
    calc
      d ≤ 0.000000665 := hgap
      _ ≤ 0.00000043 * 1.55 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left zeta_sub_zeta_pow_six_norm_lower (by norm_num)
  calc
    _ ≤ (1 + 1.63) * 0.00000043 :=
      mul_le_mul (add_le_add_right candidate_bounds.2.le _) hc
        (div_nonneg hd.le hsep.le) (by norm_num)
    _ ≤ _ := by norm_num

end TDCSG.Seven

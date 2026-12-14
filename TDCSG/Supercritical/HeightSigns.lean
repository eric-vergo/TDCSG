/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.HeightEmbedding

/-!
# Positive projections of conjugate directions

The multiplier `z` is arbitrary and nonzero. The statements therefore
apply to either sign of the real projection, or to any other nonzero
real linear functional on the conjugate plane.
-/

public section

open Complex
open scoped ComplexConjugate

namespace TDCSG.Supercritical.Height

variable {z w : ℂ}

private theorem adjacent_ne (hz : z ≠ 0) (hi : w.im ≠ 0)
    (h : z.re = 0) : (z * w).re ≠ 0 := by
  have h' : z.im ≠ 0 := fun he ↦ hz (Complex.ext h he)
  rw [mul_re, h, zero_mul, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero h' hi)

private theorem pair_sum (z : ℂ) (hw : ‖w‖ = 1) :
    (z * w).re + (z * w⁻¹).re = 2 * w.re * z.re := by
  rw [Complex.inv_eq_conj hw, mul_re, mul_re, conj_re, conj_im]
  ring

private theorem pair_neg (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0) (hr : w.re ≠ 0)
    (hp : (z * w).re ≤ 0) (hm : (z * w⁻¹).re ≤ 0) : w.re * z.re < 0 := by
  have he := pair_sum z hw
  by_contra! h
  have h₀ : z.re = 0 := (mul_eq_zero.mp (show w.re * z.re = 0 by linarith)).resolve_left hr
  exact adjacent_ne hz hi h₀ (by linarith)

/-- Three consecutive conjugates suffice when the turn has negative real part. -/
theorem triple (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0) (hr : w.re < 0) :
    ∃ p : ℤ, -1 ≤ p ∧ p ≤ 1 ∧ 0 < (z * w ^ p).re := by
  by_contra! h
  have hp := h 1 (by decide) le_rfl
  have hm := h (-1) le_rfl (by decide)
  have hc := h 0 (by decide) (by decide)
  rw [zpow_one] at hp
  rw [zpow_neg_one] at hm
  rw [zpow_zero, mul_one] at hc
  exact (pair_neg hz hw hi hr.ne hp hm).not_ge (mul_nonneg_of_nonpos_of_nonpos hr.le hc)

/-- If the first and second turns have real parts of opposite signs,
one may skip the central direction entirely. -/
theorem gap (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0)
    (hr : w.re * (w ^ 2).re < 0) :
    ∃ p : ℤ, -2 ≤ p ∧ p ≤ 2 ∧ p ≠ 0 ∧ 0 < (z * w ^ p).re := by
  by_contra! h
  have hp := h 1 (by decide) (by decide) (by decide)
  have hm := h (-1) (by decide) (by decide) (by decide)
  have hp' := h 2 (by decide) le_rfl (by decide)
  have hm' := h (-2) le_rfl (by decide) (by decide)
  rw [zpow_one] at hp
  rw [zpow_neg_one] at hm
  rw [zpow_ofNat] at hp'
  rw [zpow_neg, zpow_ofNat] at hm'
  have ha := pair_neg hz hw hi (left_ne_zero_of_mul hr.ne) hp hm
  have he := pair_sum z (show ‖w ^ 2‖ = 1 by rw [norm_pow, hw, one_pow])
  have hb : (w ^ 2).re * z.re ≤ 0 := by linarith
  rcases mul_neg_iff.mp hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (mul_pos_of_neg_of_neg h₂ (neg_of_mul_neg_right ha h₁.le)).not_ge hb
  · exact (mul_pos h₂ (pos_of_mul_neg_right ha h₁.le)).not_ge hb

/-- Four consecutive conjugates suffice for the turn used at order fourteen. -/
theorem quadruple (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0) (hr : w.re < 0.5) :
    ∃ p : ℤ, -1 ≤ p ∧ p ≤ 2 ∧ 0 < (z * w ^ p).re := by
  by_contra! h
  have hp := h 1 (by decide) (by decide)
  have hm := h (-1) le_rfl (by decide)
  have hc := h 0 (by decide) (by decide)
  have hq := h 2 (by decide) le_rfl
  rw [zpow_one] at hp
  rw [zpow_neg_one] at hm
  rw [zpow_zero, mul_one] at hc
  rw [zpow_ofNat] at hq
  have he := pair_sum (z * w) hw
  have hw₀ := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  rw [mul_inv_cancel_right₀ hw₀, mul_assoc, ← sq] at he
  have hsum : z.re + (z * w).re < 0 := by
    by_contra! h'
    exact adjacent_ne hz hi (by linarith) (by linarith)
  linarith [pair_sum z hw, mul_lt_mul_of_neg_right hr hsum]

/-- Reflected variant for an angle measured in the opposite direction. -/
theorem quadruple_neg (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0) (hr : w.re < 0.5) :
    ∃ p : ℤ, -2 ≤ p ∧ p ≤ 1 ∧ 0 < (z * w ^ p).re := by
  obtain ⟨p, hp, hp', h⟩ := quadruple hz (w := conj w) (by rwa [norm_conj])
    (by rwa [conj_im, neg_ne_zero]) hr
  exact ⟨-p, by omega, by omega, by rwa [zpow_neg, ← inv_zpow, Complex.inv_eq_conj hw]⟩

end TDCSG.Supercritical.Height

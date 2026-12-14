/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.HeightAngles
public import TDCSG.Supercritical.HeightSigns

/-!
# Finding an increasing step within the legal angular window

For orders at least twenty, take the three powers centred near a thirty-degree
offset. For orders thirteen through nineteen, centre on the target direction,
avoiding the central power when its error is below two degrees.
-/

public section

open Complex TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Height

variable {n k : ℕ} {z w : ℂ} {δ α : ℝ}

private theorem wide_window (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0)
    (hr : w.re < 0) (ha : 0 < α) (hb : α ≤ π / 20) (hd : |δ - π / 6| ≤ α) :
    ∃ p : ℤ, π / 90 ≤ |δ - p * (2 * α)| ∧ |δ - p * (2 * α)| ≤ 29 * π / 90 ∧
      0 < (z * w ^ p).re := by
  obtain ⟨p, hp, hp', h⟩ := triple hz hw hi hr
  obtain ⟨hl, hh⟩ := abs_le.mp hd
  refine ⟨p, ?_, ?_, h⟩
  · apply le_trans _ (le_abs_self _)
    have hp₁ : (p : ℝ) ≤ 1 := by exact_mod_cast hp'
    nlinarith
  · have hp₁ : -(1 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₂ : (p : ℝ) ≤ 1 := by exact_mod_cast hp'
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem central_gap (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0)
    (hr : w.re * (w ^ 2).re < 0) (ha : π / 20 ≤ α) (hb : α ≤ π / 13)
    (hd : |δ| < π / 90) :
    ∃ p : ℤ, π / 90 ≤ |δ - p * (2 * α)| ∧ |δ - p * (2 * α)| ≤ 29 * π / 90 ∧
      0 < (z * w ^ p).re := by
  obtain ⟨p, hp, hp', hp₀, h⟩ := gap hz hw hi hr
  obtain ⟨hl, hh⟩ := abs_lt.mp hd
  refine ⟨p, ?_, ?_, h⟩
  · rcases lt_or_gt_of_ne hp₀ with hneg | hpos
    · have h₁ : (p : ℝ) ≤ -1 := by exact_mod_cast (show p ≤ -1 by omega)
      exact le_trans (by nlinarith [Real.pi_pos]) (le_abs_self _)
    · have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      exact le_trans (by nlinarith [Real.pi_pos]) (neg_le_abs _)
  · have hp₁ : -(2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₂ : (p : ℝ) ≤ 2 := by exact_mod_cast hp'
    exact abs_le.mpr ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private theorem central_window (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0)
    (hr : w.re < 0 ∨ w.re < 0.5 ∧ α ≤ π / 14) (ha : π / 20 ≤ α) (hb : α ≤ π / 13)
    (hd : |δ| ≤ α) (hd' : π / 90 ≤ |δ|) :
    ∃ p : ℤ, π / 90 ≤ |δ - p * (2 * α)| ∧ |δ - p * (2 * α)| ≤ 29 * π / 90 ∧
      0 < (z * w ^ p).re := by
  obtain ⟨hl, hh⟩ := abs_le.mp hd
  have aux (p : ℤ) : π / 90 ≤ |δ - p * (2 * α)| := by
    rcases lt_trichotomy p 0 with hneg | rfl | hpos
    · have h₁ : (p : ℝ) ≤ -1 := by exact_mod_cast (show p ≤ -1 by omega)
      exact le_trans (by nlinarith [Real.pi_pos]) (le_abs_self _)
    · simpa using hd'
    · have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      exact le_trans (by nlinarith [Real.pi_pos]) (neg_le_abs _)
  rcases hr with hr | ⟨hr, ha'⟩
  · obtain ⟨p, hp, hp', h⟩ := triple hz hw hi hr
    have hp₁ : -(1 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₂ : (p : ℝ) ≤ 1 := by exact_mod_cast hp'
    exact ⟨p, aux p, abs_le.mpr ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, h⟩
  rcases le_total 0 δ with hδ | hδ
  · obtain ⟨p, hp, hp', h⟩ := quadruple hz hw hi hr
    have hp₁ : -(1 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₂ : (p : ℝ) ≤ 2 := by exact_mod_cast hp'
    exact ⟨p, aux p, abs_le.mpr ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, h⟩
  · obtain ⟨p, hp, hp', h⟩ := quadruple_neg hz hw hi hr
    have hp₁ : -(2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₂ : (p : ℝ) ≤ 1 := by exact_mod_cast hp'
    exact ⟨p, aux p, abs_le.mpr ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, h⟩

private theorem window (hn : 13 ≤ n) (hz : z ≠ 0) (hw : ‖w‖ = 1) (hi : w.im ≠ 0)
    (hr : (w.re < 0 ∧ 0 < (w ^ 2).re) ∨
      (n = 14 ∧ 0 < w.re ∧ w.re < 0.5 ∧ (w ^ 2).re < 0))
    (hd : |δ - (if 20 ≤ n then π / 6 else 0)| ≤ π / n) :
    ∃ p : ℤ, π / 90 ≤ |δ - p * (2 * (π / n))| ∧
      |δ - p * (2 * (π / n))| ≤ 29 * π / 90 ∧ 0 < (z * w ^ p).re := by
  split at hd
  next hn' =>
    have hb : π / n ≤ π / 20 := by gcongr; exact_mod_cast hn'
    exact wide_window hz hw hi (hr.resolve_right (fun h ↦ by omega)).1 (by positivity) hb hd
  next hn' =>
    have ha : π / 20 ≤ π / n := by gcongr; exact_mod_cast (show n ≤ 20 by omega)
    have hb : π / n ≤ π / 13 := by gcongr; exact_mod_cast hn
    rw [sub_zero] at hd
    rcases lt_or_ge |δ| (π / 90) with h | h
    · apply central_gap hz hw hi _ ha hb h
      rcases hr with ⟨h₁, h₂⟩ | ⟨-, h₁, -, h₂⟩
      · exact mul_neg_of_neg_of_pos h₁ h₂
      · exact mul_neg_of_pos_of_neg h₁ h₂
    · apply central_window hz hw hi _ ha hb hd h
      rcases hr with h | ⟨rfl, -, hr, -⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨hr, by norm_num⟩

/-- In any prescribed projection of the conjugate plane there is a
strictly positive step that keeps the chart coordinate in the annulus. -/
theorem positive_step (hn : 13 ≤ n) (hk : k.Coprime n)
    (hr : let w := Letter.factor n .a ^ k
          (w.re < 0 ∧ 0 < (w ^ 2).re) ∨
            (n = 14 ∧ 0 < w.re ∧ w.re < 0.5 ∧ (w ^ 2).re < 0))
    {y z : ℂ} (hz : z ≠ 0) (hl : 0.05 ≤ ‖y‖) (hh : ‖y‖ ≤ 1.98) :
    ∃ u : ℂ, u ^ n = 1 ∧ 0.05 ≤ ‖2 * u - y‖ ∧ ‖2 * u - y‖ ≤ 1.98 ∧ 0 < (z * u ^ k).re := by
  let ω := Letter.factor n .a
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_factor (by omega)
  have hw : ‖ω ^ k‖ = 1 := Annulus.norm_factor_pow n k
  have hi : (ω ^ k).im ≠ 0 := by
    intro h
    apply (hω.pow_of_coprime k hk).pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega)
    have hc : (ω ^ k)⁻¹ = ω ^ k := by
      rw [inv_eq_conj hw]
      apply Complex.ext <;> simp only [conj_re, conj_im, h, neg_zero]
    rw [sq]
    nth_rw 1 [← hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero))
  obtain ⟨j, δ, hd, he⟩ := nearest (by omega : 7 ≤ n) y (if 20 ≤ n then π / 6 else 0)
  have hj : ‖ω ^ j‖ = 1 := Annulus.norm_factor_pow n j
  have hj₀ := norm_ne_zero_iff.mp (hj.trans_ne one_ne_zero)
  obtain ⟨p, hp, hp', h⟩ := window hn (mul_ne_zero hz (pow_ne_zero k hj₀)) hw hi hr hd
  have hb := step_bounds hl hh hp hp'
  rw [← step_sq hj he p] at hb
  refine ⟨ω ^ j * ω ^ p, ?_, (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hb.1,
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hb.2, ?_⟩
  · rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hω.pow_eq_one, one_pow, one_mul,
      ← zpow_natCast, ← zpow_mul, mul_comm p, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
  · rw [mul_pow, ← mul_assoc, ← zpow_natCast (ω ^ p), ← zpow_mul, mul_comm p, zpow_mul,
      zpow_natCast]
    exact h

end TDCSG.Supercritical.Height

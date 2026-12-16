/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskVarianceCriterion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The sharp natural exponent for three taps of equal modulus

The cubic identity retains three differences of rephased residuals.
The lazy walk estimate applies without spacing or phase restrictions.
-/

namespace TDCSG.Walls.MaskVariance

open Finset

private theorem cubic (a b d u v w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hA : ‖u ^ 2 / (v * w)‖ = 1) (hB : ‖v ^ 2 / (u * w)‖ = 1)
    (hD : ‖w ^ 2 / (u * v)‖ = 1) (c : ℂ → ℂ) (x : ℂ) :
    let A : Step := ⟨b + d - 2 * a, u ^ 2 / (v * w), hA⟩
    let B : Step := ⟨a + d - 2 * b, v ^ 2 / (u * w), hB⟩
    let D : Step := ⟨a + b - 2 * d, w ^ 2 / (u * v), hD⟩
    let R (z : ℂ) := u * c (z - a) + v * c (z - b) + w * c (z - d)
    c x - walk A B D c x = (grad A (fun z ↦ R (z + a) / u) x +
      grad B (fun z ↦ R (z + b) / v) x + grad D (fun z ↦ R (z + d) / w) x) / 6 := by
  simp only [walk, grad]
  field_simp
  ring_nf

/-- The quadratic estimate for three equal moduli. The third position
may coincide with one of the first two. -/
public theorem equal {a b d u v w : ℂ} (hab : a ≠ b)
    (hv : ‖v‖ = ‖u‖) (hw : ‖w‖ = ‖u‖)
    {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) (x : ℂ) :
    ‖u‖ * ‖c x‖ ^ 2 ≤ 16 * ε * M := by
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have hε := (norm_nonneg _).trans (he x)
  by_cases hu : u = 0
  · rw [hu, norm_zero, zero_mul]
    positivity
  have h₀ := norm_pos_iff.mpr hu
  have hv₀ : v ≠ 0 := norm_pos_iff.mp (hv.symm ▸ h₀)
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ h₀)
  have hA : ‖u ^ 2 / (v * w)‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, hv, hw, sq, div_self (by positivity)]
  have hB : ‖v ^ 2 / (u * w)‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, hv, hw, sq, div_self (by positivity)]
  have hD : ‖w ^ 2 / (u * v)‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, hv, hw, sq, div_self (by positivity)]
  let A : Step := ⟨b + d - 2 * a, u ^ 2 / (v * w), hA⟩
  let B : Step := ⟨a + d - 2 * b, v ^ 2 / (u * w), hB⟩
  let D : Step := ⟨a + b - 2 * d, w ^ 2 / (u * v), hD⟩
  have ha : A.shift ≠ 0 ∨ B.shift ≠ 0 ∨ D.shift ≠ 0 := by
    by_contra! h
    apply hab
    simp only [A, B] at h
    linear_combination (h.2.1 - h.1) / 3
  let R (z : ℂ) := u * c (z - a) + v * c (z - b) + w * c (z - d)
  have hr (t s : ℂ) (hs : ‖s‖ = ‖u‖) (z : ℂ) : ‖R (z + t) / s‖ ≤ ε / ‖u‖ := by
    rw [norm_div, hs]
    exact div_le_div_of_nonneg_right (he _) h₀.le
  have h := criterion A B D ha hc hm (hr a u rfl) (hr b v hv) (hr d w hw)
    (cubic a b d u v w hu hv₀ hw₀ hA hB hD c) x
  exact (mul_le_mul_of_nonneg_left h h₀.le).trans_eq (by field_simp)

/-- Quadratic stability for any selected tap on a three-point support. -/
public theorem equal_bound {a b d : ℂ} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {w c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hv : ‖w b‖ = ‖w a‖) (hw : ‖w d‖ = ‖w a‖)
    (he : ∀ z, ‖MaskPower.mask {a, b, d} w c z‖ ≤ ε)
    {t : ℂ} (ht : t ∈ ({a, b, d} : Finset ℂ)) (x : ℂ) :
    ‖w t‖ * ‖c x‖ ^ 2 ≤ 16 * ε * M := by
  have ht' : ‖w t‖ = ‖w a‖ := by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rfl
    · exact hv
    · exact hw
  rw [ht']
  refine equal hab hv hw hc hm (d := d) (fun z ↦ ?_) x
  have ha : a ∉ ({b, d} : Finset ℂ) := by simp [hab, had]
  simpa only [MaskPower.mask, sum_insert ha, sum_pair hbd, add_assoc] using he z

/-- At unit mass budget the uniform estimate holds exactly for natural
powers at least two. Necessity already uses just the support `{0, 1, 3}`. -/
public theorem power_iff (n : ℕ) :
    (∃ K : ℝ, 0 < K ∧ ∀ {a b d : ℂ}, a ≠ b → a ≠ d → b ≠ d →
      ∀ {w c : ℂ → ℂ} {ε : ℝ}, Summable c → (∑' z, ‖c z‖) ≤ 1 →
      ‖w b‖ = ‖w a‖ → ‖w d‖ = ‖w a‖ →
      (∀ z, ‖MaskPower.mask {a, b, d} w c z‖ ≤ ε) →
      ∀ t ∈ ({a, b, d} : Finset ℂ), ∀ x, ‖w t‖ * ‖c x‖ ^ n ≤ K * ε) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨K, hK, hk⟩
    by_contra! hn
    obtain ⟨ω, hω, _, h⟩ := MaskEqual.equal_lower
    obtain ⟨c, ε, _, hc, hm, he, hl⟩ := h K hK
    let w (z : ℂ) := if z = 0 then 1 else if z = 1 then ω else ω ^ 2
    have he' (z : ℂ) : ‖MaskPower.mask {0, 1, 3} w c z‖ ≤ ε := by
      norm_num [MaskPower.mask, w, ← add_assoc]
      exact he z
    have hb := hk (a := 0) (b := 1) (d := 3) (w := w) (by norm_num) (by norm_num)
      (by norm_num) hc hm (by simp [w, hω]) (by norm_num [w, norm_pow, hω]) he' 0 (by simp) 0
    simp only [w, ite_true, norm_one, one_mul] at hb
    have h₀ := (hc.norm.le_tsum 0 (fun _ _ ↦ norm_nonneg _)).trans hm
    exact hl.not_ge ((pow_one ‖c 0‖).symm.le.trans
      ((pow_le_pow_of_le_one (norm_nonneg _) h₀ (show n ≤ 1 by omega)).trans hb))
  · intro hn
    refine ⟨16, by norm_num, ?_⟩
    intro a b d hab had hbd w c ε hc hm hv hw he t ht x
    have hx := (hc.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm
    have hb := equal_bound hab had hbd hc hm hv hw he ht x
    rw [mul_one] at hb
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hx hn)
      (norm_nonneg _)).trans hb

end TDCSG.Walls.MaskVariance

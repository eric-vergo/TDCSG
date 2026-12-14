/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StrideMellinExpansion
public import TDCSG.Continuation.StrideMellinDilation

/-!
# Subtracted Mellin integral for any periodic row

The two signed tails separately factor into the Mellin transform at unit
scale and a periodic series. Reflection exchanges the two tails.
-/

@[expose] public section

noncomputable section

open Complex
open scoped Real

namespace TDCSG.Continuation.StrideMellin

variable {N : ℕ} [NeZero N] {s : ℂ}

private def base (u : ℝ) : ℂ := (1 + (u : ℂ) ^ 2)⁻¹

private def shape (r : ℂ) (u : ℝ) : ℂ :=
  I • ((u : ℂ) ^ (1 : ℂ) • base u) + r • ((u : ℂ) ^ (2 : ℂ) • base u)

private theorem shape_mellin (r : ℂ) (hs : 1 < s.re) (ht : s.re < 2) :
    HasMellin (shape r) (1 - s)
      (I * π / (2 * sin (π * (s / 2))) - r * π / (2 * cos (π * (s / 2)))) := by
  have he : 0 < (1 - s + 1).re ∧ (1 - s + 1).re < 2 := by
    simp only [add_re, sub_re, one_re]; constructor <;> linarith
  have ho : 0 < (1 - s + 2).re ∧ (1 - s + 2).re < 2 := by
    simp only [add_re, sub_re, one_re, re_ofNat]; constructor <;> linarith
  obtain ⟨ce, ve⟩ := CotangentSpectrum.mellin_square he.1 he.2
  obtain ⟨co, vo⟩ := CotangentSpectrum.mellin_square ho.1 ho.2
  have h₁ := (MellinConvergent.cpow_smul.mpr ce).const_smul I
  have h₂ := (MellinConvergent.cpow_smul.mpr co).const_smul r
  refine ⟨(hasMellin_add h₁ h₂).1, (hasMellin_add h₁ h₂).2.trans ?_⟩
  rw [mellin_const_smul, mellin_const_smul, mellin_cpow_smul, mellin_cpow_smul, ve, vo,
    show (π : ℂ) * ((1 - s + 1) / 2) = π - π * (s / 2) by ring,
    show (π : ℂ) * ((1 - s + 2) / 2) = π - (π * (s / 2) - π / 2) by ring,
    sin_pi_sub, sin_pi_sub, sin_sub_pi_div_two, smul_eq_mul, smul_eq_mul]
  ring

private theorem scale_shape (r : ℂ) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    scale x (shape r) u =
      (I * u + r * (u : ℂ) ^ 2 / x) / ((x : ℂ) ^ 2 + (u : ℂ) ^ 2) := by
  have hn : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hd : (x : ℂ) ^ 2 + (u : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show x ^ 2 + u ^ 2 ≠ 0 by positivity)
  have h : 1 + ((x : ℂ)⁻¹ * u) ^ 2 = ((x : ℂ) ^ 2 + (u : ℂ) ^ 2) / (x : ℂ) ^ 2 := by
    field_simp
  simp only [scale, shape, real_smul, smul_eq_mul, cpow_one, cpow_ofNat, base,
    ofReal_mul, ofReal_inv, h, inv_div]
  field_simp

private theorem differences (u : ℝ) (n : ℕ) :
    difference u (-(↑n + 1)) = scale (n + 1) (shape 1) u ∧
    difference u (↑n + 1) = scale (n + 1) (shape (-1)) u := by
  have hx : (0 : ℝ) < n + 1 := by positivity
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hx.ne'
  have hm : (n : ℂ) + 1 - I * u ≠ 0 := by
    intro h
    exact hx.ne' (by simpa using congrArg Complex.re h)
  have hp : -((n : ℂ) + 1) - I * u ≠ 0 := by
    intro h
    exact hx.ne' (by simpa only [sub_re, neg_re, add_re, natCast_re, one_re, mul_re, I_re,
      ofReal_im, zero_mul, mul_zero, sub_zero, zero_re, neg_eq_zero] using congrArg Complex.re h)
  have hd : ((n : ℂ) + 1) ^ 2 + (u : ℂ) ^ 2 =
      -(-((n : ℂ) + 1) - I * u) * ((n : ℂ) + 1 - I * u) := by
    linear_combination (u : ℂ) ^ 2 * I_mul_I
  simp only [scale_shape _ u hx, difference, ofReal_add, ofReal_natCast, ofReal_one, Int.cast_neg,
    Int.cast_add, Int.cast_natCast, Int.cast_one, hd]
  constructor <;> field_simp <;> ring_nf <;> rw [I_sq] <;> ring

/-- The subtracted matrix identity tested against any single entry. The row
need not be multiplicative or supported on units. -/
theorem corrected_mellin (a : ZMod N → ℂ) (hs : 1 < s.re) (ht : s.re < 2) :
    HasMellin (corrected a) (1 - s)
      (I * π / sin (π * (s / 2)) * ((series a s + series (fun x ↦ a (-x)) s) / 2) +
       π / cos (π * (s / 2)) * ((series a s - series (fun x ↦ a (-x)) s) / 2)) := by
  have he : corrected a = fun u ↦
      dilates (fun x ↦ a (-x)) (shape 1) u + dilates a (shape (-1)) u := by
    funext u
    rw [paired_sum]
    simp only [dilates, (differences u _).1, (differences u _).2]
  have hn := dilates_mellin (fun x ↦ a (-x)) hs (shape_mellin 1 hs ht)
  have hp := dilates_mellin a hs (shape_mellin (-1) hs ht)
  rw [he]
  refine ⟨(hasMellin_add hn.1 hp.1).1, (hasMellin_add hn.1 hp.1).2.trans ?_⟩
  rw [hn.2, hp.2]
  ring

end TDCSG.Continuation.StrideMellin

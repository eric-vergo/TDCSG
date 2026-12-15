/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModel
public import TDCSG.Walls.GoldenPairBasic

/-!
# Squared distances in the two fivefold planes

Exchanging the planes twice gives conjugation. This realizes a squared
length as a cyclotomic product. The weight-zero constraint improves the
norm bound by a factor of five.
-/

public section

open TDCSG.Five TDCSG.Five.Label TDCSG.Five.GoldenPair
open scoped ComplexConjugate

namespace TDCSG.Walls.StarMeter

/-- Doubling the direction indices exchanges the two projections up to conjugation. -/
theorem exchange (a : Label) :
    ∃ b : Label, weight b = weight a ∧ proj b = internal a ∧ internal b = conj (proj a) := by
  let e : Fin 5 ≃ Fin 5 := ⟨fun j ↦ j + j, fun j ↦ j + j + j,
    by intro j; fin_cases j <;> rfl, by intro j; fin_cases j <;> rfl⟩
  let b : Label := a ∘ e.symm
  have hb (j : Fin 5) : b (e j) = a j := by simp [b]
  have he (j : Fin 5) : dir (e j) = dir j ^ 2 := by rw [sq, ← dir_add]; rfl
  refine ⟨b, Equiv.sum_comp e.symm a, ?_, ?_⟩
  · change (∑ j, (b j : ℂ) * dir j) = ∑ j, (a j : ℂ) * dir j ^ 2
    exact (Fintype.sum_equiv e _ _ fun j ↦ by rw [hb, he]).symm
  · change (∑ j, (b j : ℂ) * dir j ^ 2) = conj (proj a)
    rw [proj_apply, map_sum]
    symm
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    rw [map_mul, map_intCast, hb, ← he, show e (e j) = -j by fin_cases j <;> rfl]
    congr 1
    simpa using dir_mul_conj_dir j 0

private theorem square_label (a : Label) :
    ∃ c : Label, proj c = ((‖proj a‖ ^ 2 : ℝ) : ℂ) ∧
      internal c = ((‖internal a‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨b, -, hb, hb'⟩ := exchange a
  obtain ⟨d, -, hd, hd'⟩ := exchange b
  refine ⟨convolution a d, ?_, ?_⟩
  · rw [proj_convolution, hd, hb', Complex.mul_conj, Complex.sq_norm]
  · rw [internal_convolution, hd', hb, Complex.mul_conj, Complex.sq_norm]

/-- A nonzero difference of squared lengths has nonzero conjugate. -/
theorem one_gap (a b : Label) (hab : ‖proj a‖ ≠ ‖proj b‖) :
    1 ≤ |‖proj a‖ ^ 2 - ‖proj b‖ ^ 2| * |‖internal a‖ ^ 2 - ‖internal b‖ ^ 2| := by
  obtain ⟨c, hc, hc'⟩ := square_label a
  obtain ⟨d, hd, hd'⟩ := square_label b
  have hp : proj (c - d) ≠ 0 := by
    rw [map_sub, hc, hd, ← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]
    exact mt (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hab
  simpa only [map_sub, internal_sub, hc, hd, hc', hd', ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using norm_product hp

/-- Integral division by the adjacent chord in both projections. -/
theorem factor (a : Label) (ha : weight a = 0) :
    ∃ d : Label, ‖proj a‖ = shortChord * ‖proj d‖ ∧
      ‖internal a‖ = longChord * ‖internal d‖ := by
  let d := ∑ j, a j • step true j
  let h := basis 1 - basis 0
  have hp : proj a = proj (convolution d h) := by
    have hh : proj h = zeta - 1 := by simp [h, dir]
    rw [proj_convolution, hh, show proj d = _ from map_sum proj _ _, Finset.sum_mul]
    simp_rw [map_zsmul, zsmul_eq_mul, mul_assoc, proj_step_mul, mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ← Int.cast_sum, ← weight_apply, ha, Int.cast_zero,
      sub_zero, proj_apply]
  have hi : internal a = internal (convolution d h) := by
    rw [← sub_eq_zero, ← internal_sub, internal_eq_zero_iff_proj_eq_zero, map_sub, hp, sub_self]
  have h₁ : ‖proj h‖ = shortChord := by
    rw [shortChord, norm_sub_rev]
    simp [h, dir]
  have h₂ : ‖internal h‖ = longChord := by
    rw [longChord, norm_sub_rev]
    simp [h, internal_sub, internal_basis, dir]
  exact ⟨d, by rw [hp, proj_convolution, norm_mul, h₁, mul_comm],
    by rw [hi, internal_convolution, norm_mul, h₂, mul_comm]⟩

/-- Sharp product bound for the difference of two squared displacements. -/
theorem zero_weight_gap (a b : Label) (ha : weight a = 0) (hb : weight b = 0)
    (hab : ‖proj a‖ ≠ ‖proj b‖) :
    5 ≤ |‖proj a‖ ^ 2 - ‖proj b‖ ^ 2| * |‖internal a‖ ^ 2 - ‖internal b‖ ^ 2| := by
  obtain ⟨d, hd, hd'⟩ := factor a ha
  obtain ⟨e, he, he'⟩ := factor b hb
  have hde := one_gap d e (by intro h; apply hab; rw [hd, he, h])
  have h5 : shortChord ^ 2 * longChord ^ 2 = 5 := by
    rw [shortChord_sq, longChord_sq]
    linear_combination -Real.goldenRatio_sq
  rw [hd, he, hd', he', mul_pow, mul_pow, mul_pow, mul_pow, ← mul_sub, ← mul_sub, abs_mul,
    abs_mul, abs_of_nonneg (sq_nonneg shortChord), abs_of_nonneg (sq_nonneg longChord),
    mul_mul_mul_comm, h5]
  linarith

/-- An adjacent chord and zero attain the bound. -/
theorem attained :
    ∃ a b : Label, weight a = 0 ∧ weight b = 0 ∧ ‖proj a‖ ≠ ‖proj b‖ ∧
      |‖proj a‖ ^ 2 - ‖proj b‖ ^ 2| * |‖internal a‖ ^ 2 - ‖internal b‖ ^ 2| = 5 := by
  let a := basis 0 - basis 1
  have ha : ‖proj a‖ = shortChord := by simp [a, shortChord, dir]
  have hi : ‖internal a‖ = longChord := by simp [a, longChord, internal_sub, internal_basis, dir]
  have h0 : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  refine ⟨a, 0, by simp [a], map_zero _, ?_, ?_⟩
  · rw [ha, map_zero, norm_zero]
    exact shortChord_pos.ne'
  rw [ha, hi, h0, map_zero, norm_zero, zero_pow (by decide), sub_zero, sub_zero,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), shortChord_sq,
    longChord_sq]
  linear_combination -Real.goldenRatio_sq

/-- Two different physical lengths cannot explain the same noisy internal reading. -/
theorem distinguish (a b : Label) (ha : weight a = 0) (hb : weight b = 0)
    (hne : ‖proj a‖ ≠ ‖proj b‖) (s ε u : ℝ) (h₁ : ‖proj a‖ ≤ 1 + s) (h₂ : ‖proj b‖ ≤ 1 + s)
    (he : 2 * ε * (1 + s) ^ 2 < 5) (hu : |u - ‖internal a‖ ^ 2| ≤ ε) :
    ε < |u - ‖internal b‖ ^ 2| := by
  by_contra! h
  have hi : |‖internal a‖ ^ 2 - ‖internal b‖ ^ 2| ≤ 2 * ε := by
    rw [abs_sub_comm] at hu
    exact (abs_sub_le _ u _).trans (by linarith)
  have hp : |‖proj a‖ ^ 2 - ‖proj b‖ ^ 2| ≤ (1 + s) ^ 2 := by
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    exact abs_le.mpr ⟨by linarith [sq_nonneg ‖proj a‖], by linarith [sq_nonneg ‖proj b‖]⟩
  exact he.not_ge ((zero_weight_gap a b ha hb hne).trans
    (by rw [mul_comm (2 * ε)]; exact mul_le_mul hp hi (abs_nonneg _) (sq_nonneg _)))

end TDCSG.Walls.StarMeter

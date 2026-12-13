/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Basic

/-!
# A signed power with chord shorter than one

For an order of at least seven the first turn suffices. For order five, negating the
second power gives a turn through one tenth of a circle.
-/

@[expose] public section

open Complex
open scoped Real

namespace TDCSG.Supercritical

/-- A signed power of the common root used to shrink translation vectors. -/
noncomputable def contraction (L : ℕ) : ℂ :=
  if L = 5 then -(exp (-(2 * π * I / L)) ^ 2) else exp (-(2 * π * I / L))

private theorem short_chord {z : ℂ} {θ : ℝ} (hz : ‖z‖ = 1) (hre : z.re = Real.cos θ)
    (hpos : 0 < θ) (hlt : θ < π / 3) : 0 < ‖1 - z‖ ∧ ‖1 - z‖ < 1 := by
  have hlo := Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos]) hlt
  have hhi := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
    (hlt.le.trans (by linarith [Real.pi_pos])) hpos
  rw [Real.cos_pi_div_three] at hlo
  rw [Real.cos_zero] at hhi
  have he : ‖1 - z‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, hz]
    simp [hre]
    ring
  constructor <;> nlinarith [norm_nonneg (1 - z)]

/-- Subtraction of this signed power from one gives a nonzero strict contraction. -/
theorem contraction_spec {L : ℕ} (h : L = 5 ∨ 7 ≤ L) :
    (∃ j : ℕ, contraction L = exp (-(2 * π * I / L)) ^ j ∨
      contraction L = -(exp (-(2 * π * I / L)) ^ j)) ∧
    0 < ‖1 - contraction L‖ ∧ ‖1 - contraction L‖ < 1 := by
  rcases h with rfl | h
  · rw [contraction, ite_eq_left rfl]
    refine ⟨⟨2, Or.inr rfl⟩, short_chord (θ := π / 5) ?_ ?_ (by positivity)
      (by linarith [Real.pi_pos])⟩
    · rw [norm_neg, norm_pow, norm_exp_rotationAngle, one_pow]
    · rw [← exp_ofReal_mul_I_re, show ((π / 5 : ℝ) : ℂ) * I =
          π * I + (2 : ℕ) * -(2 * π * I / (5 : ℕ)) by push_cast; ring,
        exp_add, exp_pi_mul_I, exp_nat_mul, neg_one_mul]
  · rw [contraction, ite_eq_right (by omega)]
    have hL : (6 : ℝ) < L := by exact_mod_cast (show 6 < L by omega)
    refine ⟨⟨1, Or.inl (pow_one _).symm⟩, short_chord (θ := 2 * π / L)
      (norm_exp_rotationAngle L) ?_ (by positivity) ?_⟩
    · rw [show -(2 * π * I / L) = ((-(2 * π / L) : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_re, Real.cos_neg]
    · calc
        _ < 2 * π / 6 := div_lt_div_of_pos_left (by positivity) (by norm_num) hL
        _ = _ := by ring

end TDCSG.Supercritical

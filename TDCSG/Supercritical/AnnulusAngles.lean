/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusBounds

/-!
# Two adjacent powers bracketing a direction

The clockwise powers on either side of a target direction have signed
residual angles `δ` and `δ - 2π/n`. Keeping both angles allows a change
of centre that avoids a prescribed central strip.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Annulus

variable {n : ℕ} {s a K δ : ℝ}

theorem norm_factor_pow (n j : ℕ) : ‖Letter.factor n .a ^ j‖ = 1 := by
  rw [norm_pow, Letter.factor, norm_exp_rotationAngle, one_pow]

/-- The first clockwise power reaching or just preceding angle zero, and
the following power. An exact hit is included. -/
theorem bracket (hn : 7 ≤ n) (z : ℂ) :
    ∃ (j : ℕ) (δ : ℝ), 0 ≤ δ ∧ δ ≤ 2 * (π / n) ∧
      Letter.factor n .a ^ j * z = (‖z‖ : ℂ) * exp (δ * I) ∧
      Letter.factor n .a ^ (j + 1) * z =
        (‖z‖ : ℂ) * exp (((δ - 2 * (π / n) : ℝ) : ℂ) * I) := by
  let θ := 2 * (π / n)
  have ht : 0 < θ := mul_pos two_pos (angle_bounds hn).1
  let a := arg z + 2 * π
  have ha : 0 < a := by unfold a; linarith [neg_pi_lt_arg z, Real.pi_pos]
  let j := ⌊a / θ⌋₊
  have hl : (j : ℝ) * θ ≤ a := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hh : a < ((j : ℝ) + 1) * θ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have he (k : ℕ) : Letter.factor n .a ^ k * z =
      (‖z‖ : ℂ) * exp (((a - k * θ : ℝ) : ℂ) * I) := by
    rw [Letter.factor, ← exp_nat_mul,
      show ((a - k * θ : ℝ) : ℂ) * I = (k : ℂ) * -(2 * π * I / n) + arg z * I + 2 * π * I by
        unfold a θ; push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one, exp_add, mul_left_comm, norm_mul_exp_arg_mul_I]
  refine ⟨j, a - j * θ, sub_nonneg.mpr hl, show _ ≤ θ by linarith, he j, ?_⟩
  rw [he, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]

theorem Bounds.sin_mono (h : Bounds n s a K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 * (π / n)) :
    0 ≤ Real.sin δ ∧ Real.sin δ ≤ Real.sin (2 * (π / n)) := by
  have ht := (angle_bounds h.hn7).2
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hδ (by linarith [Real.pi_pos]),
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht hδ'⟩

/-- The sine gap of the adjacent powers is large enough to leave the inner strip. -/
theorem Bounds.sin_gap (h : Bounds n s a K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 * (π / n)) :
    a < Real.sin δ + Real.sin (2 * (π / n) - δ) := by
  have h₁ := (h.sin_mono hδ hδ').1
  have h₂ := (h.sin_mono (sub_nonneg.mpr hδ') (sub_le_self _ hδ)).1
  have he := Real.sin_add δ (2 * (π / n) - δ)
  rw [add_sub_cancel] at he
  linarith [h.hgap, mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * (π / n) - δ)) h₁,
    mul_le_mul_of_nonneg_right (Real.cos_le_one δ) h₂]

end TDCSG.Supercritical.Annulus

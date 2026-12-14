/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PhaseCompressionBasic
public import TDCSG.Continuation.PeriodicSeriesComparison
public import TDCSG.Physics.PhaseCompressionZeta
import Mathlib.Topology.Order.IntermediateValue

/-!
# An extra real zero from a single state

The same-state power readout at modulus twelve continues off one as the
Riemann zeta function times its normalized divisor polynomial. There is a
real argument strictly between one half and one where the polynomial and
readout vanish and the zeta factor is nonzero.
-/

@[expose] public noncomputable section

open Filter Set Topology TDCSG.Continuation.PeriodicSeries

namespace TDCSG.Physics.PhaseCompression

/-- The continuation of the state readout. -/
def continued (s : ℂ) : ℂ := extension 12 (fun n ↦ readout state n) s

private theorem readout_periodic : Function.Periodic (fun n : ℕ ↦ readout state n) 12 := by
  intro n
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem ones_periodic : Function.Periodic (fun _ : ℕ ↦ (1 : ℂ)) 1 :=
  fun _ ↦ rfl

private theorem constant_eq_zeta {s : ℂ} (hs : s ≠ 1) :
    extension 1 (fun _ ↦ 1) s = riemannZeta s := by
  simpa [ZMod.LFunction_modOne_eq] using extension_eq_LFunction (fun _ : ZMod 1 ↦ 1) hs

/-- The continued readout splits into the normalized finite factor and zeta at
all complex arguments off the possible pole. -/
theorem continued_eq {s : ℂ} (hs : s ≠ 1) : continued s = polynomial s * riemannZeta s := by
  have h := readout_represents.cleared_eq support_ne_zero s
  simp only [character_one, cleared, ite_eq_right hs] at h
  change _ = polynomial s * _ at h
  rw [← extension_eq_quotient (by decide) readout_periodic hs,
    ← extension_eq_quotient (by decide) ones_periodic hs,
    constant_eq_zeta hs, mul_left_comm (polynomial s)] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs) h

/-- The exact Dirichlet polynomial before normalizing the state. -/
theorem polynomial_explicit (s : ℂ) :
    9 * polynomial s = 9 - 5 / (2 : ℂ) ^ s - 10 / (3 : ℂ) ^ s - 8 / (4 : ℂ) ^ s +
      2 / (6 : ℂ) ^ s + 12 / (12 : ℂ) ^ s := by
  norm_num [polynomial, support, coefficient, integerCoefficient, Finset.sum_insert]
  ring

/-- The residue of the normalized readout at one. -/
theorem readout_mean : mean 12 (fun n : ℕ ↦ readout state n) = 5 / 18 := by
  have h := readout_represents.mean_eq support_ne_zero
  rw [show mean 1 (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n) = 1 by
    simp [mean], mul_one] at h
  have hp : polynomial 1 = (5 / 18 : ℂ) := by
    have he := polynomial_explicit 1
    norm_num at he
    linear_combination he / 9
  rw [h, ← hp]
  simp [polynomial]

/-- The real finite factor before dividing by nine. -/
def realPolynomial (x : ℝ) : ℝ :=
  9 - 5 / (2 : ℝ) ^ x - 10 / (3 : ℝ) ^ x - 8 / (4 : ℝ) ^ x +
    2 / (6 : ℝ) ^ x + 12 / (12 : ℝ) ^ x

theorem polynomial_real (x : ℝ) : 9 * polynomial x = (realPolynomial x : ℂ) := by
  rw [polynomial_explicit]
  norm_num [realPolynomial, Complex.ofReal_cpow]

theorem realPolynomial_one : realPolynomial 1 = 5 / 2 := by
  norm_num [realPolynomial, Real.rpow_one]

private theorem continuous_realPolynomial : Continuous realPolynomial := by
  have h (a c : ℝ) (ha : 0 < a) : Continuous (fun x : ℝ ↦ c / a ^ x) :=
    continuous_const.div (Real.continuous_const_rpow ha.ne')
      fun x ↦ (Real.rpow_pos_of_pos ha x).ne'
  exact (((((continuous_const.sub (h 2 5 (by norm_num))).sub (h 3 10 (by norm_num))).sub
    (h 4 8 (by norm_num))).add (h 6 2 (by norm_num))).add (h 12 12 (by norm_num)))

private theorem inv_sqrt_two_gt : (707 / 1000 : ℝ) < (√2)⁻¹ := by
  rw [← one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < √2)]
  have h : √(2 : ℝ) < 1000 / 707 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private theorem inv_sqrt_three_gt : (577 / 1000 : ℝ) < (√3)⁻¹ := by
  rw [← one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < √3)]
  have h : √(3 : ℝ) < 1000 / 577 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private theorem inv_sqrt_six_lt : (√6)⁻¹ < (409 / 1000 : ℝ) := by
  rw [← one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < √6)]
  have h : (1000 / 409 : ℝ) < √6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

theorem realPolynomial_half : realPolynomial (1 / 2) < 0 := by
  have h₄ : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  have h₁₂ : √(12 : ℝ) = 2 * √3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), h₄]
  rw [realPolynomial, ← Real.sqrt_eq_rpow (2 : ℝ), ← Real.sqrt_eq_rpow (3 : ℝ),
    ← Real.sqrt_eq_rpow (4 : ℝ), ← Real.sqrt_eq_rpow (6 : ℝ), ← Real.sqrt_eq_rpow (12 : ℝ),
    h₄, h₁₂]
  norm_num [div_eq_mul_inv, mul_inv]
  linarith [inv_sqrt_two_gt, inv_sqrt_three_gt, inv_sqrt_six_lt]

/-- The finite factor has a real zero strictly between one half and one. -/
theorem polynomial_real_zero : ∃ x : ℝ, 1 / 2 < x ∧ x < 1 ∧ polynomial x = 0 := by
  obtain ⟨x, ⟨hl, hu⟩, hx⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    continuous_realPolynomial.continuousOn
    (show (0 : ℝ) ∈ Icc (realPolynomial (1 / 2)) (realPolynomial 1) from
      ⟨realPolynomial_half.le, by rw [realPolynomial_one]; norm_num⟩)
  have hl' : 1 / 2 < x := hl.lt_of_ne fun he ↦ realPolynomial_half.ne (he ▸ hx)
  have hu' : x < 1 := hu.lt_of_ne fun he ↦ by
    rw [he, realPolynomial_one] at hx
    norm_num at hx
  have hz : (9 : ℂ) * polynomial x = 0 := by simp [polynomial_real, hx]
  exact ⟨x, hl', hu', (mul_eq_zero.mp hz).resolve_left (by norm_num)⟩

/-- A real zero of the continued same-state readout at which zeta is nonzero. -/
theorem exists_extra_real_zero : ∃ x : ℝ, 1 / 2 < x ∧ x < 1 ∧
    polynomial x = 0 ∧ continued x = 0 ∧ riemannZeta x ≠ 0 := by
  obtain ⟨x, hl, hu, hp⟩ := polynomial_real_zero
  refine ⟨x, hl, hu, hp, ?_, zeta_real_ne_zero (by linarith) hu⟩
  rw [continued_eq (Complex.ofReal_ne_one.mpr hu.ne), hp, zero_mul]

end TDCSG.Physics.PhaseCompression

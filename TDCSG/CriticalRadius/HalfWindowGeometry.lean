/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Monotonicity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Return geometry in a half-turn disk -/

@[expose] public section

open Complex Function
open scoped Real

namespace TDCSG.CriticalRadius.HalfWindow

variable {n k : ℕ}

/-- The factor of the right generator. -/
noncomputable def factor (n : ℕ) : ℂ := exp (-(2 * π * I / n))

/-- A right rotation in coordinates centered at the half-turn disk. -/
def spin (a u : ℂ) : ℂ := 2 + a * (u - 2)

/-- A left half turn followed by a right rotation, in the left chart. -/
def halfReturn (a u : ℂ) : ℂ := spin a (-u)

theorem norm_factor (n : ℕ) : ‖factor n‖ = 1 := norm_exp_rotationAngle n

theorem factor_pow (hn : n ≠ 0) : factor n ^ n = 1 := exp_rotationAngle_pow_self hn

theorem factor_ne_zero (n : ℕ) : factor n ≠ 0 := exp_ne_zero _

@[simp] theorem spin_one (u : ℂ) : spin 1 u = u := by unfold spin; ring

theorem spin_mul (a b u : ℂ) : spin a (spin b u) = spin (a * b) u := by
  unfold spin
  ring

theorem norm_one_sub_inv {a : ℂ} (ha : ‖a‖ = 1) : ‖1 - a⁻¹‖ = ‖1 - a‖ := by
  have ha₀ : a ≠ 0 := fun h ↦ by simp [h] at ha
  calc
    ‖1 - a⁻¹‖ = ‖a * (1 - a⁻¹)‖ := by rw [norm_mul, ha, one_mul]
    _ = ‖a - 1‖ := by rw [mul_sub, mul_one, mul_inv_cancel₀ ha₀]
    _ = ‖1 - a‖ := norm_sub_rev ..

/-- At or below the chord radius, a legal spin has its target at the tangency point. -/
theorem eq_contact_of_spin {a u : ℂ} {h : ℝ} (ha : ‖a‖ = 1)
    (hh : h ≤ ‖1 - a‖) (hu : ‖u‖ ≤ h) (hv : ‖spin a u‖ ≤ h) :
    spin a u = 1 - a := by
  let c : ℂ := 1 - a
  let d : ℂ := spin a u - c
  have hp : ‖c + d‖ ≤ ‖c‖ := by
    simpa [d, add_comm c] using hv.trans hh
  have hm : ‖c - d‖ ≤ ‖c‖ := by
    have he : c - d = -(a * u) := by dsimp [d, c, spin]; ring
    rw [he, norm_neg, norm_mul, ha, one_mul]
    exact hu.trans hh
  have h := parallelogram_law_with_norm ℝ c d
  have hps : ‖c + d‖ ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hms : ‖c - d‖ ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hd : ‖d‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((sq_eq_zero_iff.mp hd)))

/-- Opposite half returns translate by twice the displacement of the centers of the visit disks. -/
theorem halfReturn_opposite {a b : ℂ} (hab : a * b = 1) (u : ℂ) :
    halfReturn b (halfReturn a u) = u + 4 * (1 - b) := by
  unfold halfReturn spin
  linear_combination (u + 2) * hab

theorem no_opposite_return {a b u : ℂ} {h : ℝ} (hab : a * b = 1)
    (hh : h < 2 * ‖1 - b‖) (hu : ‖u‖ ≤ h) :
    ¬ ‖halfReturn b (halfReturn a u)‖ ≤ h := by
  intro hv
  have htriangle := norm_sub_le (halfReturn b (halfReturn a u)) u
  have he : halfReturn b (halfReturn a u) - u = 4 * (1 - b) := by
    rw [halfReturn_opposite hab, add_sub_cancel_left]
  rw [he, norm_mul] at htriangle
  norm_num at htriangle
  linarith

/-- A same-direction string has period dividing twice the right order. -/
theorem halfReturn_period {a : ℂ} (ha : a ≠ -1) (hn : a ^ n = 1) (u : ℂ) :
    IsPeriodicPt (halfReturn a) (2 * n) u := by
  let c : ℂ := 2 * (1 - a) / (1 + a)
  have hc : (1 + a) * c = 2 * (1 - a) := by
    have h₀ : 1 + a ≠ 0 := fun h ↦ ha (by linear_combination h)
    dsimp [c]
    field_simp
  have hiter (k : ℕ) : (halfReturn a)^[k] u = c + (-a) ^ k * (u - c) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih, pow_succ]
      unfold halfReturn spin
      linear_combination -hc
  rw [IsPeriodicPt, IsFixedPt, hiter, pow_mul, neg_sq, ← pow_mul, mul_comm 2 n,
    pow_mul, hn, one_pow, one_mul, add_sub_cancel]

/-- Chord length for a power with its exponent in the standard residue interval. -/
theorem chord_eq_sin (hn : n ≠ 0) (hk : k ≤ n) :
    ‖1 - factor n ^ k‖ = 2 * Real.sin (π * k / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hx : π * k / n ≤ π := (div_le_iff₀ hn').mpr
    (mul_le_mul_of_nonneg_left hk' Real.pi_pos.le)
  rw [norm_sub_rev, factor, ← exp_nat_mul,
    show (k : ℂ) * -(2 * π * I / n) = I * ((-(2 * π * k / n) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show -(2 * π * (k : ℝ) / n) / 2 = -(π * k / n) by ring, Real.sin_neg,
    mul_neg, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hx))]

/-- Every nonzero non-nearest residue has at least the second chord length. -/
theorem second_chord_le {n k : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (hk' : k ≤ n - 2) :
    2 * Real.sin (2 * π / (n : ℝ)) ≤ ‖1 - factor n ^ k‖ := by
  rw [chord_eq_sin (by omega) (by omega : k ≤ n)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk₀ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : (k : ℝ) + 2 ≤ n := by exact_mod_cast (show k + 2 ≤ n by omega)
  have hleft : 2 * π / (n : ℝ) ≤ π * (k : ℝ) / n := by
    apply (div_le_div_iff_of_pos_right hn').2
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hk₀ Real.pi_pos.le
  have hright : 2 * π / (n : ℝ) ≤ π - π * (k : ℝ) / n := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn', mul_comm 2 π, ← mul_add]
    simpa [add_comm] using mul_le_mul_of_nonneg_left hk₁ Real.pi_pos.le
  have ha : -(π / 2) ≤ 2 * π / (n : ℝ) := by
    have : 0 ≤ 2 * π / (n : ℝ) := by positivity
    linarith [Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases h : π * (k : ℝ) / n ≤ π / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two ha h hleft
  · rw [← Real.sin_pi_sub (π * (k : ℝ) / n)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two ha (by linarith) hright

theorem second_chord_lt_twice_first {n : ℕ} (hn : 5 ≤ n) :
    2 * Real.sin (2 * π / (n : ℝ)) < 2 * ‖1 - factor n‖ := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < π / (n : ℝ) := by positivity
  have hq : π / (n : ℝ) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hq
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0) hq.le hp
  rw [Real.cos_zero] at hc
  have hchord := chord_eq_sin (n := n) (k := 1) (by omega) (by omega)
  rw [pow_one] at hchord
  rw [hchord, Nat.cast_one,
    mul_one, show 2 * π / (n : ℝ) = 2 * (π / n) by ring, Real.sin_two_mul]
  nlinarith [mul_pos hs (sub_pos.mpr hc)]

theorem factor_ne_neg_one (hn : 5 ≤ n) : factor n ≠ -1 := by
  intro h
  have hc := chord_eq_sin (n := n) (k := 1) (by omega) (by omega)
  rw [pow_one, h, show (1 : ℂ) - -1 = 2 by norm_num, Complex.norm_two, Nat.cast_one,
    mul_one] at hc
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : π / (n : ℝ) < π / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := π / n) (y := π / 2)
    (by linarith [show 0 ≤ π / (n : ℝ) by positivity, Real.pi_pos]) le_rfl ha
  rw [Real.sin_pi_div_two] at hs
  linarith

end TDCSG.CriticalRadius.HalfWindow

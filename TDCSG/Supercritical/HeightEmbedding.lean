/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.QuarticCosets
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Additive extensions of cyclotomic conjugation

The embedding of the cyclotomic field need only preserve sums on the
larger space of arbitrary chart coordinates. Its extension by linear
algebra over the rationals need not be continuous.
-/

public section

open Polynomial IntermediateField Complex TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Supercritical.Height

variable {n k : ℕ}

/-- Extend a cyclotomic embedding to all coordinates by rational linearity. -/
theorem exists_extension (hn : 0 < n) (hk : k.Coprime n) :
    ∃ F : ℂ →ₗ[ℚ] ℂ, ∀ u : ℂ, u ^ n = 1 → F u = u ^ k := by
  let : NeZero n := ⟨hn.ne'⟩
  let ω := Letter.factor n .a
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_factor hn.ne'
  have hi : IsIntegral ℚ ω := (hω.isIntegral hn).tower_top
  let B := IntermediateField.adjoin.powerBasis hi
  have hz : aeval (ω ^ k) (minpoly ℚ B.gen) = 0 := by
    rw [show B.gen = AdjoinSimple.gen ℚ ω from rfl, minpoly_gen,
      ← cyclotomic_eq_minpoly_rat hω hn, cyclotomic_eq_minpoly_rat (hω.pow_of_coprime k hk) hn]
    exact minpoly.aeval _ _
  let φ := B.lift (ω ^ k) hz
  obtain ⟨F, hF⟩ := LinearMap.exists_extend
    (p := (IntermediateField.adjoin ℚ {ω}).toSubalgebra.toSubmodule) φ.toLinearMap
  refine ⟨F, fun u hu ↦ ?_⟩
  obtain ⟨j, _, rfl⟩ := hω.eq_pow_of_pow_eq_one hu
  have h : F (ω ^ j) = φ (B.gen ^ j) := LinearMap.congr_fun hF (B.gen ^ j)
  rw [h, map_pow, show φ B.gen = ω ^ k from B.lift_gen _ _, ← pow_mul, mul_comm, pow_mul]

private theorem exists_exponent (hn : 13 ≤ n) (hne : n ≠ 14) :
    ∃ k : ℕ, k.Coprime n ∧ 3 * n < 8 * k ∧ 2 * k < n := by
  let k := if n % 2 = 1 then n / 2 else if n % 4 = 0 then n / 2 - 1 else n / 2 - 2
  have h : n - 2 * k = 1 ∨ (n - 2 * k = 2 ∨ n - 2 * k = 4) ∧ ¬ 2 ∣ k := by
    unfold k
    split_ifs <;> omega
  refine ⟨k, Nat.coprime_of_dvd ?_, by unfold k; split_ifs <;> omega, by omega⟩
  intro p hp hpk hpn
  have hd := Nat.dvd_sub hpn (dvd_mul_of_dvd_right hpk 2)
  rcases h with h | ⟨h, hodd⟩
  · rw [h] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  · have hp₂ : p ∣ 2 := by
      rcases h with h | h
      · rwa [h] at hd
      · exact hp.dvd_of_dvd_pow (n := 2) (by rwa [h] at hd)
    have : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hp₂) hp.two_le
    exact hodd (this ▸ hpk)

private theorem factor_re (n k : ℕ) :
    (Letter.factor n .a ^ k).re = Real.cos (2 * k * π / n) := by
  rw [Letter.factor, ← exp_nat_mul, show (k : ℂ) * -(2 * π * I / n) =
    ((-(2 * (k : ℝ) * π / n) : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re, Real.cos_neg]

private theorem square_re {w : ℂ} (hw : ‖w‖ = 1) :
    (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
  rw [sq, mul_re]
  nlinarith [sq_norm_sub_sq_re w]

/-- Choose an exponent for which the first and second neighbours
point to opposite sides of the imaginary axis. The first neighbour
points left except at order fourteen. -/
theorem exists_embedding (hn : 13 ≤ n) :
    ∃ k : ℕ, k.Coprime n ∧
      let w := Letter.factor n .a ^ k
      (w.re < 0 ∧ 0 < (w ^ 2).re) ∨
        (n = 14 ∧ 0 < w.re ∧ w.re < 0.5 ∧ (w ^ 2).re < 0) := by
  have hw (k : ℕ) : ‖Letter.factor n .a ^ k‖ = 1 := by
    rw [norm_pow, Letter.factor, norm_exp_rotationAngle, one_pow]
  by_cases hne : n = 14
  · subst n
    refine ⟨3, by decide, Or.inr ⟨rfl, ?_⟩⟩
    rw [square_re (hw 3), factor_re]
    norm_num
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := 2 * 3 * π / 14) (y := π / 2) (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := π / 3) (y := 2 * 3 * π / 14) (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_two] at hl
    rw [Real.cos_pi_div_three] at hh
    norm_num at hl hh
    exact ⟨hl, by linarith, by nlinarith⟩
  obtain ⟨k, hk, hl, hh⟩ := exists_exponent hn hne
  have hn' : (0 : ℝ) < n := by positivity
  have hl' : 3 * π / 4 < 2 * k * π / n := by
    rw [lt_div_iff₀ hn']
    have h : 3 * (n : ℝ) < 8 * k := by exact_mod_cast hl
    linarith [mul_lt_mul_of_pos_right h Real.pi_pos]
  have hh' : 2 * k * π / n ≤ π := by
    rw [div_le_iff₀ hn']
    have h : 2 * (k : ℝ) < n := by exact_mod_cast hh
    linarith [mul_lt_mul_of_pos_right h Real.pi_pos]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hh' hl'
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four] at hc
  refine ⟨k, hk, Or.inl ?_⟩
  rw [square_re (hw k), factor_re]
  have hs := Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)
  exact ⟨by linarith, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩

end TDCSG.Supercritical.Height

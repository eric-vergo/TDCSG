/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePowerLowerWitness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Unit circle zeros obstruct stability of a fixed mask

Multiplication by a phase on each translate turns a zero at a unit
complex number into a zero at one. This preserves both the peak and
the absolute mass, including for a nonreal step.
-/

open Polynomial Finset

namespace TDCSG.Walls.SparsePower

noncomputable section

variable {u d : ℂ} {P : ℂ[X]} {n p : ℕ} {K : ℝ}

private theorem rotate_dvd (hP : (X - C u) ^ n ∣ P) :
    (1 - X) ^ n ∣ P.comp (C u * X) := by
  obtain ⟨Q, rfl⟩ := hP
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp,
    show C u * X - C u = (1 - X) * (-C u) by ring, mul_pow, mul_assoc]
  exact dvd_mul_right _ _

private theorem phase_act (hu : ‖u‖ = 1) (hd : d ≠ 0) (P : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    act d P (fun x ↦ u ^ (-⌊(x / d).re⌋) * f (x / d)) z =
      u ^ (-⌊(z / d).re⌋) * act 1 (P.comp (C u * X)) f (z / d) := by
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have step (j : ℕ) : (z - j * d) / d = z / d - j := by
    rw [sub_div, mul_div_cancel_right₀ _ hd]
  have phase (j : ℕ) : u ^ (-⌊(z / d - j).re⌋) = u ^ (-⌊(z / d).re⌋) * u ^ j := by
    rw [Complex.sub_re, Complex.natCast_re, Int.floor_sub_natCast, neg_sub,
      sub_eq_neg_add, zpow_add₀ hu', zpow_natCast]
  rw [P.as_sum_support_C_mul_X_pow, Polynomial.sum_comp, act_sum, act_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
    C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, act_monomial, act_monomial,
    step, phase, mul_one]
  ring

/-- If a fixed polynomial mask has a unit circle root of multiplicity at
least `n`, no power at most `n` works. Finite signals of mass at most
one suffice, for every prescribed nonzero translation step. -/
public theorem unit_counterexample (hu : ‖u‖ = 1) (hd : d ≠ 0)
    (hP : (X - C u) ^ n ∣ P) (hp : p ≤ n) (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖act d P c z‖ ≤ ε) ∧ K * ε < ‖c 0‖ ^ p := by
  obtain ⟨f, ε, hf, hs, hm, he, h⟩ := counterexample (rotate_dvd hP) hp hK
  let e := Equiv.divRight₀ d hd
  let c (x : ℂ) := u ^ (-⌊(x / d).re⌋) * f (x / d)
  have hc (x : ℂ) : ‖c x‖ = ‖f (e x)‖ := by
    rw [show c x = u ^ (-⌊(x / d).re⌋) * f (e x) from rfl, norm_mul, norm_zpow, hu,
      one_zpow, one_mul]
  refine ⟨c, ε, (hf.preimage e.injective.injOn).subset ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact fun h' ↦ hx (mul_eq_zero_of_right _ h')
  · apply Summable.of_norm
    exact (e.summable_iff.mpr (summable_norm_iff.mpr hs)).congr fun x ↦ (hc x).symm
  · simp_rw [hc]
    exact (e.tsum_eq (fun z ↦ ‖f z‖)).trans_le hm
  · intro z
    unfold c
    rw [phase_act hu hd, norm_mul, norm_zpow, hu, one_zpow, one_mul]
    exact he _
  · rw [hc, show e 0 = 0 from zero_div d]
    exact h

end

end TDCSG.Walls.SparsePower

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePowerBasic
public import TDCSG.Walls.MaskPowerLower
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Difference masks on prescribed integer nodes

The leading coefficient functional for Lagrange interpolation kills
each falling factorial below the last degree. The resulting polynomial
has a high order zero at one, so its mask factors through the ordinary
backward difference of the same order.
-/

open Polynomial Finset

namespace TDCSG.Walls.SparsePower

noncomputable section

variable {s : Finset ℕ} {b p : ℕ} {a d : ℂ} {K : ℝ}

/-- Barycentric interpolation weights of the integer nodes. -/
@[expose] public def weights (s : Finset ℕ) : ℕ → ℂ :=
  Lagrange.nodalWeight s (Nat.cast : ℕ → ℂ)

public theorem weights_ne_zero (hb : b ∈ s) : weights s b ≠ 0 :=
  Lagrange.nodalWeight_ne_zero Nat.cast_injective.injOn hb

/-- The binomial moments strictly below order `s.card - 1` all vanish. -/
public theorem moment {k : ℕ} (hk : k < s.card - 1) :
    ∑ j ∈ s, (j.choose k : ℂ) * weights s j = 0 := by
  have h : (descPochhammer ℂ k).natDegree < s.card - 1 := by
    rwa [descPochhammer_natDegree]
  have h' : (descPochhammer ℂ k).degree < s.card := by
    apply degree_le_natDegree.trans_lt
    exact_mod_cast h.trans_le (Nat.sub_le _ _)
  have e := Lagrange.coeff_eq_sum (Nat.cast_injective (R := ℂ)).injOn h'
  rw [coeff_eq_zero_of_natDegree_lt h] at e
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) :
    (k.factorial : ℂ) ≠ 0)
  rw [mul_zero, mul_sum]
  simpa only [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, div_eq_mul_inv, mul_assoc, weights, Lagrange.nodalWeight, prod_inv_distrib]
    using e.symm

/-- The fixed mask on the prescribed nodes contains a full difference factor. -/
public theorem difference_dvd (s : Finset ℕ) :
    (1 - X) ^ (s.card - 1) ∣ ∑ j ∈ s, monomial j (weights s j) := by
  let P := ∑ j ∈ s, monomial j (weights s j)
  have h : X ^ (s.card - 1) ∣ taylor 1 P := by
    refine X_pow_dvd_iff.mpr fun k hk ↦ ?_
    simp only [P, map_sum, finsetSum_coeff, taylor_coeff, hasseDeriv_monomial, eval_monomial,
      one_pow, mul_one]
    exact moment hk
  obtain ⟨q, hq⟩ := h
  have e := congrArg (taylor (-1 : ℂ)) hq
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_X_pow, map_neg, C_1,
    show (X : ℂ[X]) + -1 = -(1 - X) by ring, neg_eq_neg_one_mul, mul_pow, mul_assoc,
    mul_left_comm] at e
  exact ⟨_, e⟩

private theorem difference_act (n : ℕ) (c : ℂ → ℂ) :
    act 1 ((1 - X) ^ n) c = MaskPower.mask (MaskPower.taps n) (MaskPower.weight n) c := by
  have e : ((1 - X) ^ n : ℂ[X]) =
      ∑ j ∈ range (n + 1), monomial j (MaskPower.weight n j) := by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [MaskPower.weight, Complex.natCast_re, Nat.floor_natCast,
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, C_1, map_natCast, one_pow,
      mul_one, show (-X : ℂ[X]) = -1 * X by ring, mul_pow]
    ring
  funext z
  rw [e, act_sum]
  simp only [MaskPower.mask, MaskPower.taps, sum_image (Nat.cast_injective (R := ℂ)).injOn,
    act_monomial, mul_one]

/-- Every fixed multiple of the order-`n` difference admits finite
counterexamples at powers at most `n`, within the unit mass budget. -/
public theorem counterexample {P : ℂ[X]} {n : ℕ} (hP : (1 - X) ^ n ∣ P) (hp : p ≤ n)
    (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖act 1 P c z‖ ≤ ε) ∧ K * ε < ‖c 0‖ ^ p := by
  obtain ⟨Q, rfl⟩ := hP
  let B := ∑ j ∈ Q.support, ‖Q.coeff j‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨c, ε, hc, hs, hm, he, h⟩ := MaskPower.lower hp
    (show 0 < K * (B + 1) by positivity)
  have hε := (norm_nonneg _).trans (he 0)
  refine ⟨c, (B + 1) * ε, hc, hs, hm, ?_, by rwa [← mul_assoc]⟩
  intro z
  rw [mul_comm _ Q, act_mul, difference_act]
  exact (act_bound 1 Q _ z he).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε)

/-- A single full set of weights defeats all smaller powers at every
designated tap, even on finite signals with mass at most one. -/
public theorem witnesses (s : Finset ℕ) (a : ℂ) (hd : d ≠ 0) :
    ∃ w : ℂ → ℂ, (∀ j ∈ s, w (a + j * d) = weights s j) ∧
      ∀ b ∈ s, ∀ p < s.card, ∀ K : ℝ, 0 < K →
        ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
          (∑' z, ‖c z‖) ≤ 1 ∧
          (∀ z, ‖MaskPower.mask (s.image fun j : ℕ ↦ a + j * d) w c z‖ ≤ ε) ∧
          K * ε < ‖w (a + b * d)‖ * ‖c 0‖ ^ p := by
  let w (z : ℂ) := weights s ⌊((z - a) / d).re⌋₊
  have hw (j : ℕ) : w (a + j * d) = weights s j := by
    simp [w, mul_div_cancel_right₀ _ hd]
  refine ⟨w, fun j _ ↦ hw j, ?_⟩
  intro b hb p hp K hK
  have hb' : 0 < ‖weights s b‖ := norm_pos_iff.mpr (weights_ne_zero hb)
  obtain ⟨c, ε, hc, hs, hm, he, h⟩ :=
    counterexample (difference_dvd s) (show p ≤ s.card - 1 by omega) (div_pos hK hb')
  let e := Equiv.divRight₀ d hd
  refine ⟨c ∘ e, ε, hc.preimage e.injective.injOn, e.summable_iff.mpr hs,
    (e.tsum_eq (fun z ↦ ‖c z‖)).trans_le hm, ?_, ?_⟩
  · intro z
    have hi : Function.Injective (fun j : ℕ ↦ a + j * d) := by
      intro i j hij
      exact Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel hij))
    have he' := he ((z - a) / d)
    rw [act_sum] at he'
    have es (j : ℕ) : e (z - (a + j * d)) = (z - a) / d - j := by
      change (z - (a + j * d)) / d = _
      rw [← sub_sub, sub_div, mul_div_cancel_right₀ _ hd]
    simpa only [MaskPower.mask, sum_image hi.injOn, Function.comp_apply, hw, es,
      act_monomial, mul_one] using he'
  · change K * ε < ‖w (a + b * d)‖ * ‖c (0 / d)‖ ^ p
    rw [hw, zero_div, mul_comm ‖_‖]
    rw [div_mul_eq_mul_div] at h
    exact (div_lt_iff₀ hb').mp h

/-- The number of prescribed integer nodes is a necessary power on
each nondegenerate affine copy. -/
public theorem lower_affine (hb : b ∈ s) (hd : d ≠ 0) (hp : p < s.card) (hK : 0 < K) :
    ¬ MaskPower.Control (s.image fun j : ℕ ↦ a + j * d) (a + b * d) p K := by
  intro h
  obtain ⟨w, _, hw⟩ := witnesses s a hd
  obtain ⟨c, ε, _, hs, hm, he, hl⟩ := hw b hb p hp K hK
  exact hl.not_ge (by simpa only [one_pow, mul_one] using h w c 1 ε hs hm he 0)

/-- On any nonempty set of integer taps, no smaller natural power works. -/
public theorem lower (hb : b ∈ s) (hp : p < s.card) (hK : 0 < K) :
    ¬ MaskPower.Control (s.image (Nat.cast : ℕ → ℂ)) b p K := by
  simpa using lower_affine (a := 0) hb one_ne_zero hp hK

end

end TDCSG.Walls.SparsePower

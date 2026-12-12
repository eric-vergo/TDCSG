/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.StrictSplit
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum.GCD

/-!
# Strict splits at order five and the candidate for order seven

Some full orbit at the fivefold critical radius contains two disjoint infinite strict
orbits. The order-seven candidate from the origin sweep is algebraic. The split
theorem for order seven assumes equality with the candidate, which the strict upper
bound in `SevenClosePair` rules out.
-/

@[expose] public section

open Polynomial Set
open scoped Real

namespace TDCSG

private theorem not_isIntegral_ratCast_of_den_ne_one {q : ℚ} (hq : q.den ≠ 1) :
    ¬ IsIntegral ℤ (q : ℝ) := by
  intro h
  obtain ⟨z, hz⟩ := h.mem_range_ratCast_iff.1 ⟨q, rfl⟩
  have hqz : (z : ℚ) = q := by exact_mod_cast hz
  exact hq (hqz ▸ Rat.den_intCast z)

namespace CriticalRadius

/-- Scaling the fivefold critical radius by half the order gives a nonintegral number. -/
theorem not_isIntegral_scaled_criticalRadius_five :
    ¬ IsIntegral ℤ (5 * criticalRadius 5 / 2) := by
  intro h
  let x := (5 * criticalRadius 5 / 2) ^ 2
  have hx : IsIntegral ℤ x := h.pow 2
  have he : (6875 / 4 : ℝ) = 175 * x - 4 * x ^ 2 := by
    dsimp [x]
    linear_combination (625 / 4 : ℝ) * criticalRadius_five_polynomial
  apply not_isIntegral_ratCast_of_den_ne_one (q := 6875 / 4) (by norm_num)
  push_cast
  rw [he]
  simpa only [Nat.cast_ofNat] using
    ((isIntegral_natCast (R := ℤ) (B := ℝ) 175).mul hx).sub
      ((isIntegral_natCast (R := ℤ) (B := ℝ) 4).mul (hx.pow 2))

/-- A full orbit at the fivefold critical radius contains two disjoint infinite strict
orbits rooted on the boundary circles. -/
theorem exists_disjoint_infinite_strictOrbits_five :
    let r := criticalRadius 5
    ∃ x ∈ diskBoundary r, ∃ y ∈ orbit 5 5 r r x ∩ diskBoundary r,
      (strictOrbit 5 r x).Infinite ∧ (strictOrbit 5 r y).Infinite ∧
        Disjoint (strictOrbit 5 r x) (strictOrbit 5 r y) := by
  apply exists_disjoint_infinite_strictOrbits_of_not_isIntegral
  simpa only [Nat.cast_ofNat] using not_isIntegral_scaled_criticalRadius_five

end CriticalRadius

namespace Seven

open CriticalRadius

local notation "θ" => (2 * Real.cos (2 * π / 7))

/-- The order-seven radius obtained by extrapolating three origin-orbit thresholds. -/
noncomputable def candidate : ℝ :=
  √((115 - 57 * θ + 75 * (θ ^ 2 - 2)) / 4)

/-- Twice the cosine of the first seventh-root angle satisfies the real cyclotomic cubic. -/
theorem theta_polynomial : θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0 := by
  let t : ℝ := 2 * π / 7
  change (2 * Real.cos t) ^ 3 + (2 * Real.cos t) ^ 2 - 2 * (2 * Real.cos t) - 1 = 0
  have he : Real.cos (3 * t) = Real.cos (2 * (2 * t)) := by
    rw [show 2 * (2 * t) = 2 * π - 3 * t by dsimp [t]; ring, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul (2 * t), Real.cos_two_mul t] at he
  have hfactor : (2 * Real.cos t - 2) *
      ((2 * Real.cos t) ^ 3 + (2 * Real.cos t) ^ 2 - 2 * (2 * Real.cos t) - 1) = 0 := by
    linear_combination -2 * he
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := t) le_rfl
    (by dsimp [t]; linarith [Real.pi_pos]) (by dsimp [t]; positivity)
  rw [Real.cos_zero] at hcos
  exact (mul_eq_zero.1 hfactor).resolve_left (by linarith)

private theorem candidate_four_sq_polynomial {x : ℝ}
    (hx : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) :
    let a := 75 * x ^ 2 - 57 * x - 35
    a ^ 3 - 327 * a ^ 2 + 4962 * a - 17137 = 0 := by
  dsimp only
  linear_combination (634257 + 528525 * x - 1383750 * x ^ 2 + 421875 * x ^ 3) * hx

/-- The squared-radius numerator is positive at every root of the real cyclotomic cubic. -/
theorem candidate_four_sq_pos {x : ℝ} (hx : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) :
    0 < 75 * x ^ 2 - 57 * x - 35 := by
  let a := 75 * x ^ 2 - 57 * x - 35
  change 0 < a
  have hpoly := candidate_four_sq_polynomial hx
  by_contra! h
  have hcube : a ^ 3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h
  linarith only [hpoly, h, sq_nonneg a, hcube]

/-- Four times the squared candidate radius is an integer quadratic in the real generator. -/
theorem candidate_four_sq : 4 * candidate ^ 2 = 75 * θ ^ 2 - 57 * θ - 35 := by
  let a := 75 * θ ^ 2 - 57 * θ - 35
  have ha : 0 < a := candidate_four_sq_pos theta_polynomial
  have he : (115 - 57 * θ + 75 * (θ ^ 2 - 2)) / 4 = a / 4 := by
    dsimp [a]
    ring
  rw [candidate, he, Real.sq_sqrt (by positivity)]
  ring

/-- The proposed sevenfold critical radius is a root of an integer sextic. -/
theorem candidate_polynomial :
    64 * candidate ^ 6 - 5232 * candidate ^ 4 + 19848 * candidate ^ 2 - 17137 = 0 := by
  calc
    _ = (4 * candidate ^ 2) ^ 3 - 327 * (4 * candidate ^ 2) ^ 2 +
        4962 * (4 * candidate ^ 2) - 17137 := by ring
    _ = 0 := by
      rw [candidate_four_sq]
      exact candidate_four_sq_polynomial theta_polynomial

/-- The proposed sevenfold critical radius is algebraic over the rationals. -/
theorem isAlgebraic_candidate : IsAlgebraic ℚ candidate := by
  refine ⟨C 64 * X ^ 6 - C 5232 * X ^ 4 + C 19848 * X ^ 2 - C 17137, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : ℚ[X] ↦ p.coeff 6) h
    norm_num [coeff_X_pow, coeff_C_mul] at this
  · simpa only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] using
      candidate_polynomial

/-- Scaling the proposed sevenfold critical radius by half the order gives a nonintegral
number. -/
theorem not_isIntegral_scaled_candidate :
    ¬ IsIntegral ℤ (7 * candidate / 2) := by
  intro h
  let d := 4 * (7 * candidate / 2) ^ 2
  have hInt (k : ℕ) := isIntegral_natCast (R := ℤ) (B := ℝ) k
  have hd : IsIntegral ℤ d := by
    simpa only [d, Nat.cast_ofNat] using (hInt 4).mul (h.pow 2)
  have he : 8 * d ^ 3 - (654 * 49) * d ^ 2 + (2481 * 49 ^ 2) * d =
      (17137 * 49 ^ 3 / 8 : ℝ) := by
    dsimp [d]
    linear_combination ((49 : ℝ) ^ 3 / 8) * candidate_polynomial
  apply not_isIntegral_ratCast_of_den_ne_one (q := 17137 * 49 ^ 3 / 8) (by norm_num)
  push_cast
  rw [← he]
  have hint := (((hInt 8).mul (hd.pow 3)).sub ((hInt (654 * 49)).mul (hd.pow 2))).add
    ((hInt (2481 * 49 ^ 2)).mul hd)
  norm_num at hint ⊢
  exact hint

/-- If the sevenfold critical radius equals the candidate, some full orbit at that radius
contains two disjoint infinite strict orbits rooted on the boundary circles. -/
theorem exists_disjoint_infinite_strictOrbits_of_criticalRadius_eq_candidate
    (h : criticalRadius 7 = candidate) :
    let r := criticalRadius 7
    ∃ x ∈ diskBoundary r, ∃ y ∈ orbit 7 7 r r x ∩ diskBoundary r,
      (strictOrbit 7 r x).Infinite ∧ (strictOrbit 7 r y).Infinite ∧
        Disjoint (strictOrbit 7 r x) (strictOrbit 7 r y) := by
  apply exists_disjoint_infinite_strictOrbits_of_not_isIntegral
  simpa only [h, Nat.cast_ofNat] using not_isIntegral_scaled_candidate

end Seven

end TDCSG

end

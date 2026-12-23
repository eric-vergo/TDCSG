/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open TDCSG.Walls Polynomial
open TDCSG.Walls.SparsePower

namespace SparsePowerLowerTests

/-- Even the middle tap of a translated, rotated sparse set obstructs a cubic bound. -/
theorem rotated {K : ℝ} (hK : 0 < K) :
    ¬ MaskPower.Control (({1, 5, 6, 17} : Finset ℕ).image
      fun j : ℕ ↦ 2 + j * Complex.I) (2 + 5 * Complex.I) 3 K := by
  simpa using lower_affine (s := {1, 5, 6, 17}) (b := 5) (a := 2) (p := 3)
    (by decide) Complex.I_ne_zero (by decide) hK

/-- At one tap the first possible exponent is already attained. -/
theorem singleton : IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ MaskPower.Control {0} 0 p K} 1 := by
  refine ⟨⟨_, MaskPower.factor_pos 1, ?_⟩, ?_⟩
  · simpa [MaskPower.power] using MaskPower.control (A := {0}) (b := 0) (by simp)
  · rintro p ⟨K, hK, hp⟩
    by_contra! h
    exact lower (s := {0}) (b := 0) (p := p) (by simp) (by simpa using h) hK (by simpa using hp)

/-- A skipped four-term mask in integer coefficients obstructs every
cubic estimate. The quotient can be checked by multiplication. -/
theorem skipped {K : ℝ} (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧
      (∀ z, ‖-10 * c z + 42 * c (z - 2) - 35 * c (z - 3) + 3 * c (z - 7)‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ 3 := by
  let P : ℂ[X] := monomial 0 (-10) + monomial 2 42 - monomial 3 35 + monomial 7 3
  have hP : (1 - X) ^ 3 ∣ P := by
    refine ⟨-10 - 30 * X - 18 * X ^ 2 - 9 * X ^ 3 - 3 * X ^ 4, ?_⟩
    norm_num [P, ← C_mul_X_pow_eq_monomial, map_ofNat]
    ring
  obtain ⟨c, ε, hc, hs, hm, he, h⟩ := counterexample hP le_rfl hK
  refine ⟨c, ε, hc, hs, hm, ?_, h⟩
  intro z
  simpa [P, act_monomial, act_C] using he z

/-- Both the root and the physical step can be nonreal. -/
theorem quarter_turn {K : ℝ} (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧
      (∀ z, ‖c (z - Complex.I) - Complex.I * c z‖ ≤ ε) ∧ K * ε < ‖c 0‖ := by
  obtain ⟨c, ε, hc, hs, hm, he, h⟩ :=
    unit_counterexample Complex.norm_I Complex.I_ne_zero
      (show (X - C Complex.I) ^ 1 ∣ X - C Complex.I by simp) le_rfl hK
  refine ⟨c, ε, hc, hs, hm, ?_, by simpa using h⟩
  intro z
  simpa [act_X, act_C] using he z

/-- Merely having a root is insufficient. The monomial at zero
shifts the signal without changing the peak. -/
theorem zero_root {c : ℂ → ℂ} {ε : ℝ} (he : ∀ z, ‖act 1 (X - C 0) c z‖ ≤ ε) :
    ‖c 0‖ ≤ ε := by
  simpa [act_X] using he 1

/-- The four taps `1, 5, 6, 17` share a quartic bound for every
designated tap and every nonzero step. -/
theorem simultaneous :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ ∀ b ∈ ({1, 5, 6, 17} : Finset ℕ),
      ∀ a d : ℂ, d ≠ 0 → MaskPower.Control
        (({1, 5, 6, 17} : Finset ℕ).image fun j : ℕ ↦ a + j * d) (a + b * d) p K} 4 := by
  exact (show ({1, 5, 6, 17} : Finset ℕ).card = 4 by decide) ▸
    uniform_isLeast {1, 5, 6, 17}

/-- A repeated root off the circle leaves the first power available. -/
theorem off_circle : ∃ K : ℝ, 0 < K ∧ Estimate 1 K ((X - C 2) ^ 5) := by
  refine fixed_iff.mpr fun z hz hd ↦ ?_
  rw [pow_one, dvd_iff_isRoot, IsRoot.def, eval_pow, eval_sub, eval_X, eval_C] at hd
  have h : z = 2 := sub_eq_zero.mp (by_contra fun hn ↦ pow_ne_zero 5 hn hd)
  norm_num [h] at hz

/-- Multiplicity four at a single nonreal unit root forces power five. -/
theorem fourth_order :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ Estimate p K ((X - C Complex.I) ^ 4)} 5 := by
  let P : ℂ[X] := (X - C Complex.I) ^ 4
  have hP : P ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  refine ⟨fixed_iff.mpr ?_, ?_⟩
  · intro z _ h
    have hle := natDegree_le_of_dvd h hP
    norm_num [natDegree_pow] at hle
  · intro p hp
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h ↦
      fixed_iff.mp hp Complex.I Complex.norm_I (pow_dvd_pow _ h))

/-- No power controls a zero polynomial with a constant independent of the input. -/
theorem zero_mask (p : ℕ) : ¬ ∃ K : ℝ, 0 < K ∧ Estimate p K 0 :=
  fun h ↦ fixed_iff.mp h 1 norm_one (dvd_zero _)

end SparsePowerLowerTests

#print axioms TDCSG.Walls.SparsePower.weights_ne_zero
#print axioms TDCSG.Walls.SparsePower.moment
#print axioms TDCSG.Walls.SparsePower.difference_dvd
#print axioms TDCSG.Walls.SparsePower.counterexample
#print axioms TDCSG.Walls.SparsePower.witnesses
#print axioms TDCSG.Walls.SparsePower.lower_affine
#print axioms TDCSG.Walls.SparsePower.lower
#print axioms TDCSG.Walls.SparsePower.unit_counterexample
#print axioms TDCSG.Walls.SparsePower.fixed_iff
#print axioms TDCSG.Walls.SparsePower.fixed_isLeast
#print axioms TDCSG.Walls.SparsePower.isLeast
#print axioms TDCSG.Walls.SparsePower.uniform_isLeast
#print axioms SparsePowerLowerTests.rotated
#print axioms SparsePowerLowerTests.singleton
#print axioms SparsePowerLowerTests.skipped
#print axioms SparsePowerLowerTests.quarter_turn
#print axioms SparsePowerLowerTests.zero_root
#print axioms SparsePowerLowerTests.simultaneous
#print axioms SparsePowerLowerTests.off_circle
#print axioms SparsePowerLowerTests.fourth_order
#print axioms SparsePowerLowerTests.zero_mask

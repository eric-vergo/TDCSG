/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.SingleRepeat
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Exact downstream checks for the zero-total gap and primitive pair tests. -/

open Fintype Polynomial
open TDCSG.Physics TDCSG.Physics.SingleRepeat TDCSG.Physics.TorsionSigned

namespace SingleRepeatChecks

/-- The two shapes in the real collision example cannot collide at any
nonzero rational scales. The prime three already separates the classes. -/
theorem original_shapes :
    ¬ ∃ s t : ℚ, s ≠ 0 ∧ t ≠ 0 ∧
      invariant (weights 1 1 s) = invariant (weights 1 2 t) := by
  intro h
  have hp := (scaled_collision_iff_factorization_modEq
    (show 0 < (1 : ℕ) by decide) (show 0 < (1 : ℕ) by decide)
    (show 0 < (1 : ℕ) by decide) (show 0 < (2 : ℕ) by decide)).mp h 3
  change 5 * (2 : ℕ).factorization 3 + (3 : ℕ).factorization 3 ≡
    5 * (2 * 3 : ℕ).factorization 3 + (7 : ℕ).factorization 3 [MOD 17] at hp
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  have h₇ : Nat.Prime 7 := by decide
  norm_num [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by decide) (show (3 : ℕ) ≠ 0 by decide),
    h₂.factorization, h₃.factorization, h₇.factorization, Finsupp.single_apply, Nat.ModEq] at hp

/-- A repeated-weight direction meets the general sufficient hypotheses. -/
theorem repeated_separated : Separated 1 1 := by
  apply separated_of_small_exponents
  · intro p
    change (2 : ℕ).factorization p < 4
    rw [(show Nat.Prime 2 by decide).factorization, Finsupp.single_apply]
    split <;> decide
  · intro p
    change (3 : ℕ).factorization p < 5
    rw [(show Nat.Prime 3 by decide).factorization, Finsupp.single_apply]
    split <;> decide

/-- The two reference triples have minimum graph cost exactly seventeen. -/
theorem reference_cost (n : ℕ) :
    (∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E),
      card E ≤ n ∧ ∃ g : E → V × V,
        gap g (Fin 3) (weights 1 1 1) ≠ gap g (Fin 3) (weights 1 2 1)) ↔ 17 ≤ n := by
  rw [separates_weights_iff (Fin 3) _ _ (total_weights _ _ _) (total_weights _ _ _)
    (by norm_num [triple, weights])]
  simp only [invariant_weights, form, product, SingleRepeat.norm]
  norm_num
  omega

/-- The level of the repeated-weight control has a rational split point. -/
theorem repeated_curve :
    ∃ w : Tetrahedron.Colour → ℚ, total w = 0 ∧
      (triple w)⁻¹ = -(1 / 2) ∧ invariant w = -192 := by
  refine ⟨weights 1 1 1, total_weights _ _ _, ?_, ?_⟩
  · norm_num [triple, weights]
  · norm_num [invariant_weights, form, product, SingleRepeat.norm]

private theorem cubic_root_ne (a : ℚ) : a ^ 3 - 3 * a - 1 ≠ 0 := by
  intro h
  let p : ℤ[X] := X ^ 3 - (C 3 * X + C 1)
  have hmonic : p.Monic := by
    apply monic_X_pow_sub
    exact (degree_add_le_of_degree_le (degree_C_mul_X_le (3 : ℤ))
      (show (C (1 : ℤ)).degree ≤ 1 from degree_C_le.trans (by decide))).trans_lt (by decide)
  have ha : aeval a p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, map_add, map_mul, map_ofNat, map_one]
    linarith
  obtain ⟨r, hr, hdvd⟩ := exists_integer_of_is_root_of_monic hmonic ha
  have hr' : a = (r : ℚ) := hr
  have hd : r ∣ (-1 : ℤ) := by simpa [p, coeff_X_pow] using hdvd
  have hunit : IsUnit r := isUnit_of_dvd_one (by simpa using hd)
  rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> rw [hr'] at h <;> norm_num at h

/-- A rational point on the curve can fail the necessary split-cubic test. -/
theorem curve_point_not_split :
    (9 : ℚ) ^ 2 + 27 = 4 * (6 / 2 : ℚ) ^ 3 * (1 : ℚ) ^ 17 ∧
      ¬ ∃ w : Tetrahedron.Colour → ℚ, total w = 0 ∧ (triple w)⁻¹ = 1 ∧ invariant w = 6 := by
  refine ⟨by norm_num, ?_⟩
  intro h
  obtain ⟨a, b, c, hs, ht, hp⟩ := (curve_x_iff_split 6 1 one_ne_zero).mp h
  norm_num at ht hp
  apply cubic_root_ne a
  linear_combination a ^ 2 * hs - a * ht + hp

#print axioms gap_factor
#print axioms all_gaps_iff
#print axioms joint_gap_ne
#print axioms gap_perm
#print axioms separates_weights_iff
#print axioms distinct_gap_eq
#print axioms total_weights
#print axioms invariant_weights
#print axioms coprime_product_norm
#print axioms factorization_product_or_norm_zero
#print axioms scaled_collision_iff
#print axioms factorization_modEq_of_scaled_collision
#print axioms scaled_collision_iff_factorization_modEq
#print axioms factorization_norm_two
#print axioms factorization_norm_three_le_one
#print axioms separated_of_small_exponents
#print axioms factors_eq_of_separated
#print axioms primitive_representation
#print axioms sameWeights_of_separated
#print axioms curve_point
#print axioms sameWeights_iff_curve_x
#print axioms curve_rhs_no_common_root
#print axioms curve_x_iff_split
#print axioms original_shapes
#print axioms repeated_separated
#print axioms reference_cost
#print axioms repeated_curve
#print axioms curve_point_not_split

end SingleRepeatChecks

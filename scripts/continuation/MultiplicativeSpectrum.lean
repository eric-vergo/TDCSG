/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.MultiplicativeSpectrumChord

open TDCSG.Continuation.MultiplicativeSpectrum Finset Polynomial Polynomial.Chebyshev

-- For the even quadratic character modulo five, the folded observer is D(3 - D).
example (χ : DirichletCharacter ℂ 5) (h₁ : χ 1 = 1) (h₂ : χ 2 = -1) (D : ℝ) :
    chordWeight χ D = (D : ℂ) * (3 - D) := by
  norm_num [chordWeight, sum_range_succ, h₁, h₂, chordMode, T_one, T_two]
  ring

-- The normalized square and its center have unordered counts 4, 4, 2 at 5/4, 5/2, 5.
example : (2 : ℂ) / 25 *
    (4 * (35 / 16) * chordMode (5 / 4) 1 + 4 * (5 / 4) * chordMode (5 / 2) 1 +
      2 * (-10) * chordMode 5 1) = 41 / 16 := by
  norm_num [chordMode, T_one]

example : (2 : ℝ) / 25 * (4 * (35 / 16) ^ 2 + 4 * (5 / 4) ^ 2 + 2 * (-10) ^ 2) = 577 / 32 := by
  norm_num

-- The algebraic frequency formula also covers distances beyond the diameter.
example : chordMode 5 2 = 7 / 2 := by
  norm_num [chordMode, T_two]

#print axioms complete_iff
#print axioms isOfFinOrder
#print axioms periodic_iff_period_dvd
#print axioms prime_dvd_denominator
#print axioms period_eq_prime_pow
#print axioms parseval
#print axioms totient_le_card
#print axioms norm_coeff_pow_eq_of_coprime
#print axioms period_eq_prime
#print axioms support_eq_primitiveRoots
#print axioms norm_sq_coeff_of_prime_period
#print axioms reading_expansion
#print axioms reading_complete_iff
#print axioms chordWeight_zero
#print axioms chord_prime_period

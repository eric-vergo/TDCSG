/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

import TDCSG.Physics.DyadicReturnSeries
import Mathlib.Tactic.NormNum

/-! Exact checks of marked counts at the quarter cut. -/

open TDCSG.Physics.DyadicReturn

-- At four bins the first two centered counts are 1 and 6.
example : recordMoment (cutWeight 3 1 : Fin 4 → ℚ) 1 = 1 := by
  rw [recordMoment_eq_sum, pow_one]
  norm_num [cutWeight, TDCSG.Physics.RadialScan.edge, Fin.sum_univ_succ]

example : recordMoment (cutWeight 3 1 : Fin 4 → ℚ) 2 = 6 := by
  rw [recordMoment_eq_sum]
  norm_num [cutWeight, TDCSG.Physics.RadialScan.edge, pow_succ, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

-- At eight bins the two counts multiply by 2 and 4 respectively.
example : recordMoment (cutWeight 7 2 : Fin 8 → ℚ) 1 = 2 := by
  rw [recordMoment_eq_sum, pow_one]
  norm_num [cutWeight, TDCSG.Physics.RadialScan.edge, Fin.sum_univ_succ]

example : recordMoment (cutWeight 7 2 : Fin 8 → ℚ) 2 = 24 := by
  rw [recordMoment_eq_sum]
  norm_num [cutWeight, TDCSG.Physics.RadialScan.edge, pow_succ, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

-- Apply the public substitution theorem directly to this exact fractional cut.
example : recordSeries (cutWeight 7 2) =
    (recordSeries (cutWeight 3 1)).subst doublingSubst :=
  cutSeries_double (n := 3) (B := 1) (by decide)

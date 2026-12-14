/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing.RandomExtremes

/-! # Downstream checks for discounted passage -/

open TDCSG.Smoothing.RandomTwist

example : discountedMean (1 / 2) (1 / 2) id Nat.succ {n | 1 ≤ n} (fun _ ↦ 1) 2 0 =
    3 / 8 := by
  norm_num [discountedMean, average]

example : discountedOccupation (1 / 2) (1 / 2) id Nat.succ {n | 1 ≤ n}
    (fun _ ↦ 1) 2 0 = 5 / 4 := by
  norm_num [discountedOccupation, average]

#print axioms discountedMean_sub_eq_occupation
#print axioms one_sub_discountedMean_one
#print axioms tendsto_laplace_of_passage_residual

#print axioms discountedPassage_residual
#print axioms tendsto_discountedMean_one_of_passage

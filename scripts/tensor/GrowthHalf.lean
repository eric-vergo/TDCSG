/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks for the sharp two-half-turn threshold -/

open TDCSG TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

/-- The first nontrivial logical dimension fails at the endpoint. -/
theorem half_turn_endpoint : ¬ ∃ p, Carries (orbit 2 2 14 14 p) 2 := by
  rw [GrowthHalf.carries_iff (by decide)]
  norm_num

/-- At common radius fifteen only the minimum width is needed. -/
theorem half_turn_above : ∃ p, Fits (orbit 2 2 15 15 p) 4 2 :=
  (GrowthHalf.fits_iff (k := 2) (by decide)).mpr (by norm_num)

/-- The bank construction also covers width one. -/
theorem half_turn_width_one : ∃ p, Bank (orbit 2 2 (5 / 2) (5 / 2) p) 1 :=
  GrowthHalf.bank (by decide) (by norm_num)

/-- A nonreal seed at the endpoint supplies at most fifteen sites. -/
theorem half_turn_endpoint_count : (orbit 2 2 14 14 Complex.I).encard ≤ (15 : ℕ∞) :=
  GrowthHalf.encard_le (by decide) (by simp) (by norm_num)

#print axioms GrowthHalf.encard_le
#print axioms GrowthHalf.bank
#print axioms GrowthHalf.fits_iff
#print axioms GrowthHalf.carries_iff

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import TDCSG.Continuation.ExitWalkMoments
import TDCSG.Continuation.ExitWalkRefinement

/-! Tests of first-hit words, the transform, grid refinement and the first two moments. -/

open TDCSG.Continuation.ExitWalk TDCSG.Continuation.ReturnResolvent
open TDCSG.Physics.DyadicReturn TDCSG.Physics.RadialScan

example : firstHit 8 2 2 (fun _ ↦ false) := by simp [firstHit, Fin.tail]

example : ¬ firstHit 8 2 4 (fun _ ↦ false) := by simp [firstHit, Fin.tail]

example : mass 8 2 2 = 1 / 4 := by
  rw [mass_step (j := 1) (by decide), mass_step (j := 0) (by decide),
    mass_step (j := 2) (by decide)]
  norm_num [mass_zero]

example : HasSum (fun t ↦ mass 8 2 t * (4 / 5 : ℝ) ^ t) (68 / 257) := by
  have h := TDCSG.Continuation.ExitWalk.hasSum_reading (n := 3) (a := 1)
    (by decide) (w := 1 / 2) (by norm_num)
  rw [reading_eq (by decide) (by norm_num) (by norm_num)] at h
  norm_num [kernel, parameter] at h
  exact h

example : HasSum (fun t ↦ mass 24 6 t * (4 / 5 : ℝ) ^ t)
    (∑' s, mass 8 2 s * (∑' t, mass 6 3 t * (4 / 5 : ℝ) ^ t) ^ s) := by
  have h := hasSum_refinement (N := 8) (j := 2) (by decide) 3
    (w := 1 / 2) (by norm_num)
  norm_num at h
  exact h

example : HasSum (fun t ↦ mass 8 2 t * t) 12 ∧
    HasSum (fun t ↦ mass 8 2 t * (t : ℝ) ^ 2) 296 := by
  have hc (p : ℕ) (i : Fin 4) : Fintype.card (SidePath 3 p i i) = (edge ℕ 3 ^ p) i i := by
    simpa using card_sidePath ℕ p i i
  have h₂ : ∀ i : Fin 4, (edge ℕ 3 ^ 2) i i = ![13, 9, 5, 1] i := by decide
  have h₄ : ∀ i : Fin 4, (edge ℕ 3 ^ 4) i i = ![309, 221, 101, 13] i := by decide
  have h := And.intro (hasSum_mean (n := 3) (a := 1) (by decide))
    (hasSum_second (n := 3) (a := 1) (by decide))
  simp only [recordMoment, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, h₂, h₄] at h
  norm_num [cutWeight, Fin.sum_univ_succ] at h
  exact h

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

import TDCSG.Continuation.ReturnResolventShifts

/-! Checks of the four-bin identification and the shifted readout on both sides of the path test. -/

open TDCSG.Continuation TDCSG.Continuation.ReturnResolvent
open TDCSG.Continuation.PeriodicSeries TDCSG.Physics.DyadicReturn Filter Topology

example : reading 3 1 (1/2 : ℚ) = 68/257 := by
  rw [reading_eq (by decide) (by norm_num) (by norm_num)]
  norm_num [kernel]

example : reading 3 1 (0 : ℚ) = 0 := by
  rw [reading_eq (by decide) (by norm_num) (by norm_num)]
  norm_num [kernel]

example : reading 0 1 (1 : ℚ) = 1 := by
  rw [reading_eq (by decide) (by norm_num) (by norm_num)]
  norm_num [kernel]

example : ∀ᶠ z : ℂ in 𝓝 0,
    HasSum (fun p : ℕ ↦ recordMoment (cutWeight 3 1) (2 * p) * z ^ (2 * p))
      ((kernel 4 1 (((1 + Complex.I * z) / (1 - Complex.I * z)) ^ 2) - 1) / 4) :=
  eventually_hasSum_even (by decide)

example (γ : Path (2 : ℂ) 1) :
    AnalyticPath.Lift γ (series 0 modEight) (extension 8 modEight) :=
  (quarter_cut γ (by norm_num) (w := 0) (by simp)).2.2

example {v : ℂ} (hv : ‖v‖ < 1) :
    residue 1 1 Complex.I v = v ^ 1 / (1 - v ^ 2) :=
  residue_eq (by decide) (by decide) Complex.isPrimitiveRoot_I hv

example {v : ℂ} (hv : ‖v‖ < 1) :
    residue 4 4 (Complex.exp (2 * Real.pi * Complex.I / (10 : ℕ))) v =
      v ^ 4 / (1 - v ^ 5) :=
  residue_eq (by decide) (by decide) (Complex.isPrimitiveRoot_exp 10 (by decide)) hv

example (γ : Path (2 : ℂ) 1) :
    ¬AnalyticPath.Lift γ (series 0 (fun k ↦ if k % 2 = 0 then 0 else 1))
      (extension 2 (fun k ↦ if k % 2 = 0 then 0 else 1)) := by
  let c : ℕ → ℂ := fun k ↦ if k % 2 = 0 then 0 else 1
  have hp : Function.Periodic c 2 := by intro k; simp [c]
  have h := (two_shift_continuation (n := 1) hp (by simp [c]) Complex.isPrimitiveRoot_I
    γ (by norm_num)).2.2
  change ¬AnalyticPath.Lift γ (series 0 c) (extension 2 c)
  rw [h]
  exact not_or.mpr ⟨by norm_num [c, mean, Finset.sum_range_succ], fun h ↦ h 1 γ.target⟩

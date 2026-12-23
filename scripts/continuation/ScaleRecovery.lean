/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.ScaleRecoveryStability

/-! Exact four-bin marked return transcripts and arbitrary-law inversion. -/

open Real MeasureTheory
open TDCSG.Continuation.ReciprocalGrid
open TDCSG.Continuation.ScaleRecovery
open TDCSG.Continuation.ReturnResolvent

noncomputable section

private def width : ℝ := TDCSG.Continuation.FiniteClock.scale 4 (1 / 2)

private theorem width_pos : 0 < width := by
  unfold width TDCSG.Continuation.FiniteClock.scale
  exact mul_pos (by norm_num) (neg_pos.mpr (log_neg (by norm_num) (by norm_num)))

private theorem four_bin (a : ℕ) (ha : a ≤ 4) (j : ℕ) :
    raw (Measure.dirac ((a : ℝ) / 4)) width j =
      kernel 4 a ((1 / 2 : ℝ) ^ (2 * j)) := by
  have hr := raw_dirac (n := 3) (a := a) (w := 1 / 2) ha (by norm_num) (j : ℝ)
  norm_num at hr
  rw [width, hr, reading_eq ha (by positivity) (by positivity),
    ← pow_mul, mul_comm j]

/-- Three exact readings of the quarter-cut marked resolvent recover a half-fold
with the same normalized width against every supported probability law. -/
example {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hL : 0 < L)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : raw μ L 1 = 68 / 257)
    (h₂ : raw μ L 2 = 4112 / 65537)
    (h₃ : raw μ L 3 = 262208 / 16777217) :
    L = width ∧ foldedLaw μ = Measure.dirac (1 / 2) := by
  have e₁ := four_bin 1 (by decide) 1
  have e₂ := four_bin 1 (by decide) 2
  have e₃ := four_bin 1 (by decide) 3
  norm_num [kernel] at e₁ e₂ e₃
  obtain ⟨hw, hf⟩ := three_readings hL width_pos (by norm_num : 0 < (1 : ℝ))
    (s := 1 / 4) (by norm_num) hμ (h₁.trans e₁.symm)
    (by simpa using h₂.trans e₂.symm) (by simpa using h₃.trans e₃.symm)
  refine ⟨hw, ?_⟩
  have hf' := foldedLaw_eq_dirac hf
  norm_num [fold] at hf'
  exact hf'

/-- The physical midpoint requires only the first two readings. -/
example {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hL : 0 < L)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : raw μ L 1 = 32 / 257) (h₂ : raw μ L 2 = 512 / 65537) :
    L = width ∧ μ = Measure.dirac (1 / 2) := by
  have e₁ := four_bin 2 (by decide) 1
  have e₂ := four_bin 2 (by decide) 2
  norm_num [kernel] at e₁ e₂
  exact midpoint_readings hL width_pos (by norm_num : 0 < (1 : ℝ)) hμ
    (by simpa using h₁.trans e₁.symm) (by simpa using h₂.trans e₂.symm)

#print axioms three_readings
#print axioms midpoint_readings
#print axioms inverse_three
#print axioms inverse_midpoint
#print axioms discrepancies
#print axioms width_distance_bound
#print axioms folded_distance_bound

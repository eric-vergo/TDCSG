/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReciprocalGrid

/-!
# Noise amplification for the equally spaced exit test

A uniform bound on the raw reading errors gives an explicit bound on
the expected value of the nonnegative certificate.
-/

@[expose] public section

open Real MeasureTheory

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

/-- Product bound for the absolute sum of Chebyshev coefficients. -/
def amplification (l : List ℝ) : ℝ := (l.map fun a ↦ 1 + |a|).prod

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L h ε : ℝ} {r : ℕ}

/-- A forward error bound for the recurrence, including the boundary at zero. -/
theorem decode_bound {d e : ℕ → ℝ} {l : List ℝ} {j : ℕ}
    (he : ∀ i ≤ l.length + j, |d i - e i| ≤ ε) :
    |decode d l j - decode e l j| ≤ ε * amplification l := by
  induction l generalizing j with
  | nil => simpa [decode, amplification] using he j (by simp)
  | cons a l ih =>
    rw [List.length_cons] at he
    have hp := abs_le.mp <| ih (j := j + 1) (fun i hi ↦ he i (by omega))
    have hm := abs_le.mp <| ih (j := if j = 0 then 1 else j - 1)
      (fun i hi ↦ he i (by split at hi <;> omega))
    have hz := mul_le_mul_of_nonneg_left (ih (j := j) (fun i hi ↦ he i (by omega))) (abs_nonneg a)
    rw [← abs_mul, abs_le] at hz
    rw [decode, decode, show amplification (a :: l) = (1 + |a|) * amplification l from rfl, abs_le]
    constructor <;> linarith

/-- A noisy match to any grid law bounds the expected certificate under
the observed law. The denominator and interpolation losses are explicit. -/
theorem noisy_test (hL : 0 < L) (hh : 0 < h) (hε : 0 ≤ ε)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (hν : ∀ᵐ t ∂ν, OnGrid r t)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ r → |raw μ L (j * h) - raw ν L (j * h)| ≤ ε) :
    (∫ t, factors (nodes r L h) (coord L h t) ∂μ) ≤
      ε * cosh (L * (r * h)) * amplification (nodes r L h) := by
  have hd (j : ℕ) (hj : j ≤ (nodes r L h).length + 0) :
      |data μ L h j - data ν L h j| ≤ ε * cosh (L * (r * h)) := by
    rw [length_nodes, add_zero] at hj
    by_cases h₀ : j = 0
    · rw [h₀, data_zero, data_zero, sub_self, abs_zero]
      exact mul_nonneg hε (cosh_pos _).le
    rw [data, data, ← sub_mul, abs_mul, abs_of_pos (cosh_pos _)]
    refine mul_le_mul (he j (by omega) hj) (cosh_le_cosh.mpr ?_) (cosh_pos _).le hε
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le) hL.le
  have ht := decode_bound hd
  rw [(test_iff hL hh (hν.mono fun _ hu ↦ hu.mem_Icc) r).mpr hν, sub_zero,
    decode_eq_integral hμ] at ht
  exact (le_abs_self _).trans ht

end

end TDCSG.Continuation.ReciprocalGrid

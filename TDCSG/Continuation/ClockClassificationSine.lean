/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassificationRows

/-!
# Sine equations for all four primitive rows
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

open Real Finset

private theorem fixed_of_half {r : ℕ} {b : ℕ → ℝ}
    (hs : ∀ i < r, b (r - 1 - i) = b i)
    (hf : ∀ i, 2 * i < r → (∑ j ∈ range r, b j * wave r i j) = √(r : ℝ) * b i) :
    Fixed r b := by
  intro i hi
  by_cases h : 2 * i < r
  · exact hf _ h
  have hw (j : ℕ) : wave r (r - 1 - i) j = wave r i j := by
    rw [wave_comm, wave_reflect j hi, wave_comm]
  simpa only [hw, hs i hi] using hf (r - 1 - i) (by omega)

private theorem fifth :
    2 * (sin (π / 10) + sin (3 * π / 10)) = √5 := by
  rw [show π / 10 = π / 2 - 2 * (π / 5) by ring,
    show 3 * π / 10 = π / 2 - π / 5 by ring, sin_pi_div_two_sub, sin_pi_div_two_sub,
    cos_two_mul, cos_pi_div_five]
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private theorem sixth :
    2 * (sin (π / 12) + sin (5 * π / 12)) = √6 := by
  rw [show π / 12 = π / 4 - π / 6 by ring, show 5 * π / 12 = π / 4 + π / 6 by ring,
    sin_sub, sin_add, cos_pi_div_six, sin_pi_div_four,
    show (6 : ℝ) = 2 * 3 by norm_num, sqrt_mul (by norm_num)]
  ring

private theorem ten_fixed {b : ℕ → ℝ}
    (h₀ : b 0 = 1) (h₁ : b 1 = 1) (h₂ : b 2 = 0) (h₃ : b 3 = 1) (h₄ : b 4 = 1) :
    Fixed 5 b := by
  apply fixed_of_half
  · intro i hi
    interval_cases i <;> norm_num [h₀, h₁, h₂, h₃, h₄]
  intro i hi
  have hw : wave 5 i 4 = wave 5 i 0 := wave_reflect (r := 5) (j := 0) i (by decide : 0 < 5)
  have hv : wave 5 i 3 = wave 5 i 1 := wave_reflect (r := 5) (j := 1) i (by decide : 1 < 5)
  norm_num [sum_range_succ, hw, hv, h₀, h₁, h₂, h₃, h₄]
  have hi' : i < 3 := by omega
  interval_cases i <;> norm_num [wave, h₀, h₁, h₂]
  · linarith [fifth]
  · rw [show 9 * π / 10 = π - π / 10 by ring, sin_pi_sub]
    linarith [fifth]
  · rw [show 15 * π / 10 = 5 * π / 10 + π by ring, sin_add_pi]
    ring

private theorem twelve_fixed {b : ℕ → ℝ}
    (h₀ : b 0 = 1) (h₁ : b 1 = 0) (h₂ : b 2 = 1)
    (h₃ : b 3 = 1) (h₄ : b 4 = 0) (h₅ : b 5 = 1) : Fixed 6 b := by
  apply fixed_of_half
  · intro i hi
    interval_cases i <;> norm_num [h₀, h₁, h₂, h₃, h₄, h₅]
  intro i hi
  have hw : wave 6 i 5 = wave 6 i 0 := wave_reflect (r := 6) (j := 0) i (by decide : 0 < 6)
  have hv : wave 6 i 3 = wave 6 i 2 := wave_reflect (r := 6) (j := 2) i (by decide : 2 < 6)
  norm_num [sum_range_succ, hw, hv, h₀, h₁, h₂, h₃, h₄, h₅]
  have hi' : i < 3 := by omega
  interval_cases i <;> norm_num [wave, h₀, h₁, h₂]
  · linarith [sixth]
  · rw [show 15 * π / 12 = 3 * π / 12 + π by ring, sin_add_pi]
    ring
  · rw [show 25 * π / 12 = π / 12 + 2 * π by ring, sin_add_two_pi]
    linarith [sixth]

/-- The four primitive sign tables solve the positive sine equation. -/
theorem PrimitiveSize.fixed {q : ℕ} (hs : PrimitiveSize q) :
    Fixed (q / 2) (fun i ↦ row q (2 * i + 1)) := by
  rcases hs with rfl | rfl | rfl | rfl
  · change Fixed 1 _
    intro i hi
    interval_cases i
    norm_num [wave, sum_range_succ, sin_pi_div_two]
  · change Fixed 2 _
    have h : PrimitiveSize 4 ∨ (4 : ℕ) = 6 := by unfold PrimitiveSize; omega
    simp only [row_eq_cuts h]
    apply fixed_of_half
    · intro i hi
      interval_cases i <;> norm_num [cuts, singleCoefficient, alternating]
    intro i hi
    rw [show i = 0 by omega]
    norm_num [sum_range_succ, cuts, singleCoefficient, alternating, wave]
    rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
    ring
  · apply ten_fixed <;> norm_num [row_eq_cuts (q := 10) (by unfold PrimitiveSize; omega),
      cuts, modTwenty, alternating]
  · apply twelve_fixed <;> norm_num [row_eq_cuts (q := 12) (by unfold PrimitiveSize; omega),
      cuts, modTwentyFour, alternating]

end

end TDCSG.Continuation.ReciprocalGrid

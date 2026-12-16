/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential decay of the contribution from repeated cyclic substrings
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Filter
open scoped Topology

/-- The exceptional count divided by `d ^ N / N ^ 2` tends to zero
when the alphabet and link counts satisfy the cube comparison. -/
theorem exceptional_ratio_tendsto_zero {q d : ℝ} (hq : 1 ≤ q) (hd : q ^ 2 < d ^ 3) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 4 * q ^ (N - N / 3) / d ^ N)
      atTop (𝓝 0) := by
  let u : ℝ := q ^ ((2 : ℝ) / 3)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hu₀ : 0 < u := Real.rpow_pos_of_pos hq₀ _
  have hu₃ : u ^ 3 = q ^ 2 := by
    change (q ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = q ^ (2 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le]
    norm_num [Real.rpow_two]
  have hd₀ : 0 < d := by
    by_contra! h
    nlinarith [sq_nonneg q, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg d)]
  have hu : u < d := by
    by_contra! h
    exact hd.not_ge (hu₃ ▸ pow_le_pow_left₀ hd₀.le h 3)
  have hb (N : ℕ) : q ^ (N - N / 3) ≤ q * u ^ N := by
    have hn : (3 : ℝ) * ((N - N / 3 : ℕ) : ℝ) ≤ 2 * N + 3 := by
      exact_mod_cast (show 3 * (N - N / 3) ≤ 2 * N + 3 by omega)
    calc
      q ^ (N - N / 3) = q ^ ((N - N / 3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ q ^ (1 + (2 / 3 : ℝ) * N) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      _ = q * u ^ N := by
        rw [Real.rpow_add hq₀, Real.rpow_one, Real.rpow_mul hq₀.le, Real.rpow_natCast]
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (div_nonneg hu₀.le hd₀.le) ((div_lt_one hd₀).mpr hu)).const_mul q
  rw [mul_zero] at ht
  apply squeeze_zero (fun N ↦ by positivity) _ ht
  intro N
  calc
    (N : ℝ) ^ 4 * q ^ (N - N / 3) / d ^ N ≤ (N : ℝ) ^ 4 * (q * u ^ N) / d ^ N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb N) (by positivity)) (by positivity)
    _ = q * ((N : ℝ) ^ 4 * (u / d) ^ N) := by rw [div_pow]; ring

end TDCSG.Smoothing.Horseshoe.Rim.RimShift

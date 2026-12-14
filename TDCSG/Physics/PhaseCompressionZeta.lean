/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.PeriodicSeriesComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The constant-coefficient factor on the positive real axis

The binary numerator is the sum of the positive differences between successive
odd and even terms. The continuation chart at depth one computes this sum.
-/

@[expose] public noncomputable section

open Filter Topology TDCSG.Continuation.PeriodicSeries

namespace TDCSG.Physics.PhaseCompression

private theorem ones_periodic : Function.Periodic (fun _ : ℕ ↦ (1 : ℂ)) 1 :=
  fun _ ↦ rfl

private abbrev etaCoefficient := sieve 2 (fun _ ↦ 1)

private theorem eta_accum (n : ℕ) : accum etaCoefficient n = if 2 ∣ n then 0 else 1 := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum, Finset.sum_range_succ, ← accum, ih]
    simp only [etaCoefficient, alternating]
    by_cases h : 2 ∣ n
    · have hn : ¬2 ∣ n + 1 := by omega
      simp [h, hn]
    · have hn : 2 ∣ n + 1 := by omega
      simp [h, hn]

private theorem eta_accum_periodic : Function.Periodic (accum etaCoefficient) 2 := by
  intro n
  simp only [eta_accum, ← Nat.dvd_add_iff_left (dvd_refl 2)]

private theorem eta_primitive (n : ℕ) :
    primitive 2 etaCoefficient n = accum etaCoefficient n - 1 / 2 := by
  norm_num [primitive, Finset.sum_range_succ, eta_accum]

private theorem delta_real (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    delta 1 x y = ((y ^ (-x) - (y + 1) ^ (-x) : ℝ) : ℂ) := by
  simp [delta, Complex.ofReal_cpow hy, Complex.ofReal_cpow (by positivity : 0 ≤ y + 1)]

private theorem delta_one_tsum {x : ℝ} (hx : 0 < x) :
    series 1 (fun _ ↦ 1) x = 1 := by
  have h := summable_series (by decide) ones_periodic (s := (x : ℂ)) (k := 1)
    (by simp; linarith)
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, delta 1 x (n + 1) =
      1 - ((((N : ℝ) + 1) ^ (-x) : ℝ) : ℂ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, delta_real _ (by positivity)]
      push_cast
      ring
  have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-x) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hx).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  apply tendsto_nhds_unique (by simpa only [series, one_mul] using h.hasSum.tendsto_sum_nat)
  have ht' : Tendsto (fun n : ℕ ↦ (1 : ℂ) - ((((n : ℝ) + 1) ^ (-x) : ℝ) : ℂ))
      atTop (𝓝 ((1 : ℂ) - (0 : ℝ))) :=
    tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
  simpa only [hsum, Complex.ofReal_zero, sub_zero] using ht'

private theorem eta_eq_series {x : ℝ} (hx : 0 < x) :
    numerator 2 1 (fun _ ↦ 1) x = series 1 (accum etaCoefficient) x := by
  have ht : 1 < (x : ℂ).re + (1 : ℕ) := by simp; linarith
  have ha := centered_sieve (by decide : 0 < 2) (by decide) ones_periodic
  have he : series 1 (primitive 2 etaCoefficient) x =
      series 1 (accum etaCoefficient) x - (1 / 2) * series 1 (fun _ ↦ 1) x := by
    unfold series
    have h₁ := summable_series (by decide) eta_accum_periodic ht
    have h₂ := summable_series (by decide) ones_periodic ht
    rw [← h₂.tsum_mul_left (1 / 2), ← h₁.tsum_sub (h₂.mul_left _)]
    apply tsum_congr
    intro n
    simp [eta_primitive, sub_mul]
  rw [numerator, entire_eq_chart ha ht, chart, boundary]
  norm_num [he, eta_primitive, accum, delta, delta_one_tsum hx]

private theorem eta_re_pos {x : ℝ} (hx : 0 < x) :
    0 < (numerator 2 1 (fun _ ↦ 1) x).re := by
  rw [eta_eq_series hx]
  have ht : 1 < (x : ℂ).re + (1 : ℕ) := by simp; linarith
  have h := summable_series (by decide) eta_accum_periodic ht
  let f (n : ℕ) := (accum etaCoefficient (n + 1) * delta 1 x (n + 1)).re
  have hs : HasSum f (series 1 (accum etaCoefficient) x).re :=
    (Complex.reCLM.hasSum h.hasSum : _)
  have hp (n : ℕ) : ((n : ℝ) + 2) ^ (-x) < ((n : ℝ) + 1) ^ (-x) :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
  have hn (n : ℕ) : 0 ≤ f n := by
    dsimp only [f]
    rw [eta_accum, delta_real _ (by positivity)]
    split
    · simp
    · simpa [add_assoc, one_add_one_eq_two] using (sub_nonneg.mpr (hp n).le)
  have h₀ : 0 < f 0 := by
    dsimp only [f]
    rw [eta_accum, delta_real _ (by positivity)]
    norm_num
    simpa using (sub_pos.mpr (hp 0))
  exact h₀.trans_le (hs.tsum_eq ▸ hs.summable.le_tsum 0 fun n _ ↦ hn n)

/-- The zeta factor is nonzero on the positive real axis below its pole, by
the positive terms of the paired alternating series. -/
theorem zeta_real_ne_zero {x : ℝ} (hx : 0 < x) (h₁ : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have hne : (x : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr h₁.ne
  have hf : factor 2 (x : ℂ) ≠ 0 := by
    have h := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr h₁)
    have he : factor 2 (x : ℂ) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      simp [factor]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h.ne)
  have he := extension_eq_LFunction (fun _ : ZMod 1 ↦ 1) hne
  rw [ZMod.LFunction_modOne_eq, one_mul, extension_eq_quotient (by decide) ones_periodic hne,
    quotient_eq (by decide) (by decide) ones_periodic hf] at he
  rw [← he]
  exact div_ne_zero (fun h ↦ by have := eta_re_pos hx; rw [h, Complex.zero_re] at this; linarith) hf

end TDCSG.Physics.PhaseCompression

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPolesRank
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mellin integral of the polynomial Mahler series

The finite pole test in `MahlerPolesRecovery` applies to the Dirichlet quotient.
The Mellin integral has an additional gamma factor.
-/

@[expose] public section

open Polynomial Filter Set Topology

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles

variable {b : ℕ} {p : ℚ[X]} {k : ℤ} {s : ℂ}

open MeasureTheory

theorem term_eq_cpow {n : ℕ} (hn : 0 < n) (s : ℂ) :
    term n s = (↑(n : ℝ) : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
    ← Complex.ofReal_log (by positivity), mul_comm, term]

private theorem exp_mellin (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s (Complex.Gamma s) := by
  constructor
  · simpa only [MellinConvergent, smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs
  · rw [Complex.Gamma_eq_integral hs]
    simp only [mellin, smul_eq_mul, Complex.GammaIntegral, mul_comm]

/-- The transform of one polynomial in the variable `exp (-t)`. -/
theorem hasMellin_polynomial (hp : p.coeff 0 = 0) (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ ((aeval (Real.exp (-t)) p : ℝ) : ℂ)) s
      (Complex.Gamma s * dirichlet p s) := by
  let f (n : ℕ) (t : ℝ) := (p.coeff n : ℂ) • (Real.exp (-(n * t)) : ℂ)
  have hi (n : ℕ) (hn : n ∈ p.support) : MellinConvergent (f n) s :=
    ((MellinConvergent.comp_mul_left (show 0 < (n : ℝ) by
      exact_mod_cast pos_of_mem_support hp hn)).mpr (exp_mellin hs).1).const_smul _
  have he : (fun t : ℝ ↦ ((aeval (Real.exp (-t)) p : ℝ) : ℂ)) =
      fun t ↦ ∑ n ∈ p.support, f n t := by
    funext t
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [f, smul_eq_mul, ← mul_neg, Real.exp_nat_mul, Complex.ofReal_mul,
      eq_ratCast, Complex.ofReal_ratCast]
  rw [he, HasMellin]
  simp only [MellinConvergent, mellin, Finset.smul_sum]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, dirichlet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' := pos_of_mem_support hp hn
  change mellin (f n) s = _
  unfold f
  rw [mellin_const_smul, mellin_comp_mul_left (fun t ↦ (Real.exp (-t) : ℂ)) s
    (show 0 < (n : ℝ) by exact_mod_cast hn'), (exp_mellin hs).2, ← term_eq_cpow hn']
  simp only [smul_eq_mul]
  ring

private theorem norm_dilate (f : ℝ → ℂ) (s : ℂ) {n : ℕ} (hn : 0 < n) :
    (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) • f (n * t)‖) =
      ‖term n s‖ * ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) • f t‖ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : ‖term n s‖ * (n : ℝ) * ‖(↑(n : ℝ) : ℂ) ^ (s - 1)‖ = 1 := by
    rw [term_eq_cpow hn, Complex.norm_cpow_eq_rpow_re_of_pos hn',
      Complex.norm_cpow_eq_rpow_re_of_pos hn', Complex.sub_re, Complex.one_re, Complex.neg_re,
      Real.rpow_sub hn', Real.rpow_neg hn'.le, Real.rpow_one]
    field_simp
  let g (u : ℝ) := ‖(u : ℂ) ^ (s - 1) • f u‖
  calc
    _ = ∫ t : ℝ in Ioi 0, ‖term n s‖ * n * g (n * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [g, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn'.le (le_of_lt ht),
        norm_smul, norm_mul, ← mul_assoc, hc, one_mul]
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hn', mul_zero, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel_right₀ hn'.ne']

private theorem integrable_series {F : ℕ → ℝ → ℂ}
    (hi : ∀ j, IntegrableOn (F j) (Ioi 0))
    (h : Summable fun j ↦ ∫ t in Ioi 0, ‖F j t‖) :
    IntegrableOn (fun t ↦ ∑' j, F j t) (Ioi 0) := by
  refine ⟨AEStronglyMeasurable.tsum (fun j ↦ (hi j).1), ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun t ↦ eNorm_tsum_le_tsum_eNorm))
  rw [lintegral_tsum (fun j ↦ (hi j).1.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h]
  exact ENNReal.ofReal_lt_top

/-- Geometric dilations preserve absolute Mellin integrability on the right half-plane. -/
theorem hasMellin_dilates (hb : 2 ≤ b) (hs : 0 < s.re) {f : ℝ → ℂ} {m : ℂ}
    (hf : HasMellin f s m) :
    HasMellin (fun t ↦ ∑' j : ℕ, f (↑(b ^ j : ℕ) * t)) s (m / factor b s) := by
  let F (j : ℕ) (t : ℝ) := (t : ℂ) ^ (s - 1) • f (↑(b ^ j : ℕ) * t)
  have hj (j : ℕ) : 0 < (↑(b ^ j : ℕ) : ℝ) := by positivity
  have hi (j : ℕ) : IntegrableOn (F j) (Ioi 0) :=
    (MellinConvergent.comp_mul_left (hj j)).mpr hf.1
  have hg := hasSum_geometric_of_norm_lt_one (norm_term_lt_one hb hs)
  have hn : Summable fun j ↦ ∫ t in Ioi 0, ‖F j t‖ := by
    refine (hg.summable.norm.mul_right (∫ t : ℝ in Ioi 0,
      ‖(t : ℂ) ^ (s - 1) • f t‖)).congr fun j ↦ ?_
    unfold F
    rw [norm_dilate f s (show 0 < b ^ j by positivity), term_pow]
  rw [HasMellin, MellinConvergent, mellin]
  simp only [smul_eq_mul, ← tsum_mul_left]
  refine ⟨integrable_series hi hn, ?_⟩
  refine (hasSum_integral_of_summable_integral_norm hi hn).unique ((hg.mul_left m).congr_fun ?_)
  intro j
  change mellin (fun t ↦ f (↑(b ^ j : ℕ) * t)) s = _
  rw [mellin_comp_mul_left f s (hj j), hf.2,
    ← term_eq_cpow (show 0 < b ^ j by positivity), term_pow, smul_eq_mul, mul_comm]

/-- Mellin transform of the actual real Mahler reading, including absolute integrability. -/
theorem hasMellin_weighted (hb : 2 ≤ b) (hp : p.coeff 0 = 0) (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ ((weighted b p (Real.exp (-t)) : ℝ) : ℂ)) s
      (Complex.Gamma s * quotient b p s) := by
  have he (t : ℝ) (j : ℕ) : Real.exp (-(↑(b ^ j : ℕ) * t)) = Real.exp (-t) ^ b ^ j := by
    rw [← mul_neg, Real.exp_nat_mul]
  simpa only [he, weighted, Complex.ofReal_tsum, quotient, mul_div_assoc] using
    hasMellin_dilates hb hs (hasMellin_polynomial hp hs)

/-- The gamma factor supplies a second possible order at the origin. -/
theorem tendsto_mellin_zero (hb : 2 ≤ b) (p : ℚ[X]) :
    Tendsto (fun s : ℂ ↦ s ^ 2 * (Complex.Gamma s * quotient b p s)) (𝓝[≠] 0)
      (𝓝 (residue b p 0)) := by
  have ht := tendsto_residue hb p 0
  rw [show mode b 0 = 0 by simp [mode]] at ht
  have h := Complex.tendsto_self_mul_Gamma_nhds_zero.mul ht
  rw [one_mul] at h
  exact h.congr fun s ↦ by ring

end TDCSG.Continuation.Mahler.Poles

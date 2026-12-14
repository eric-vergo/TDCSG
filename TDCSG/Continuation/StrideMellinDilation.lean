/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.CotangentSpectrumBeta
public import TDCSG.Continuation.PeriodicSeries

/-!
# Mellin integrals of sums of dilates

The change of variables preserves the integral of the absolute value when
the dilation includes the Jacobian. Thus absolute convergence of the
coefficient series justifies the interchange.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real

namespace TDCSG.Continuation.StrideMellin

variable {N : ℕ} [NeZero N] {s : ℂ}

/-- Ordinary periodic Dirichlet series, with the finite-difference continuation. -/
def series (a : ZMod N → ℂ) := PeriodicSeries.extension N (fun n ↦ a n)

omit [NeZero N] in
theorem periodic (a : ZMod N → ℂ) : Function.Periodic (fun n : ℕ ↦ a n) N := by
  intro n
  simp

/-- The defining convergent Dirichlet sum in the right half-plane. -/
theorem hasSum_series (a : ZMod N → ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ a (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s) (series a s) :=
  PeriodicSeries.hasSum_extension (NeZero.pos N) (periodic a) hs

/-- Dilation including its normalizing Jacobian. -/
def scale (x : ℝ) (f : ℝ → ℂ) (u : ℝ) := x⁻¹ • f (x⁻¹ * u)

private theorem scale_integrable {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) : IntegrableOn (scale x f) (Ioi 0) := by
  have h : IntegrableOn (fun u ↦ f (x⁻¹ * u)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 (inv_pos.mpr hx)).mpr (by rwa [mul_zero])
  exact h.smul x⁻¹

private theorem scale_integral (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ u in Ioi 0, scale x f u) = ∫ u in Ioi 0, f u := by
  simp only [scale, integral_smul, integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hx),
    mul_zero, inv_inv, inv_smul_smul₀ hx.ne']

private theorem scale_norm (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ u in Ioi 0, ‖scale x f u‖) = ∫ u in Ioi 0, ‖f u‖ := by
  simp only [scale, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le, integral_const_mul,
    integral_comp_mul_left_Ioi (fun v ↦ ‖f v‖) 0 (inv_pos.mpr hx), mul_zero, inv_inv,
    smul_eq_mul, inv_mul_cancel_left₀ hx.ne']

private theorem integral_sum {F : ℕ → ℝ → ℂ} (h : ∀ n, IntegrableOn (F n) (Ioi 0))
    (hs : Summable fun n ↦ ∫ u in Ioi 0, ‖F n u‖) :
    IntegrableOn (fun u ↦ ∑' n, F n u) (Ioi 0) := by
  refine ⟨AEStronglyMeasurable.tsum (fun i ↦ (h i).1), ?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun u ↦ eNorm_tsum_le_tsum_eNorm))
  rw [lintegral_tsum (fun n ↦ (h n).1.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (h _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

/-- Dilates at all positive integer scales with an arbitrary periodic coefficient. -/
def dilates (a : ZMod N → ℂ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∑' n : ℕ, a (↑(n + 1) : ZMod N) * scale (n + 1) g u

private theorem scale_cpow (g : ℝ → ℂ) (s c : ℂ) {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    (u : ℂ) ^ (-s) * (c * scale x g u) =
      c / (x : ℂ) ^ s * scale x (fun t ↦ (t : ℂ) ^ (-s) * g t) u := by
  have hn : (x : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.ne'))
  simp only [scale, real_smul]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (inv_pos.mpr hx).le hu.le, ofReal_inv,
    inv_cpow_ofReal_nonneg hx.le, ← cpow_neg, neg_neg]
  field_simp

/-- The Mellin transform of a sum of dilates, including absolute integrability. -/
theorem dilates_mellin (a : ZMod N → ℂ) (hs : 1 < s.re) {g : ℝ → ℂ} {m : ℂ}
    (hg : HasMellin g (1 - s) m) : HasMellin (dilates a g) (1 - s) (series a s * m) := by
  let f (u : ℝ) := (u : ℂ) ^ (-s) * g u
  have hf : IntegrableOn f (Ioi 0) := by
    simpa only [MellinConvergent, show 1 - s - 1 = -s by ring, smul_eq_mul] using hg.1
  have hm : (∫ u in Ioi 0, f u) = m := by
    simpa only [mellin, show 1 - s - 1 = -s by ring, smul_eq_mul] using hg.2
  let c (n : ℕ) := a (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s
  let F (n : ℕ) (u : ℝ) := c n * scale (n + 1) f u
  have hc : HasSum c (series a s) := hasSum_series a hs
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (scale_integrable hf (show (0 : ℝ) < n + 1 by positivity)).const_mul _
  have ht : Summable fun n ↦ ∫ u in Ioi 0, ‖F n u‖ := by
    refine (hc.summable.norm.mul_right (∫ u in Ioi 0, ‖f u‖)).congr fun n ↦ ?_
    simp only [F, norm_mul, integral_const_mul, scale_norm f (show (0 : ℝ) < n + 1 by positivity)]
  have he : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (1 - s - 1) • dilates a g u)
      (fun u ↦ ∑' n, F n u) (Ioi 0) := by
    intro u hu
    simp only [smul_eq_mul, dilates, show 1 - s - 1 = -s by ring, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simpa only [ofReal_add, ofReal_one, ofReal_natCast] using
      scale_cpow g s (a (↑(n + 1) : ZMod N)) (show (0 : ℝ) < n + 1 by positivity) hu
  refine ⟨(integral_sum hi ht).congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi he]
  refine (hasSum_integral_of_summable_integral_norm hi ht).unique ((hc.mul_right m).congr_fun ?_)
  intro n
  simp only [F, integral_const_mul, scale_integral f (show (0 : ℝ) < n + 1 by positivity), hm]

end TDCSG.Continuation.StrideMellin

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealJetKernel
public import TDCSG.Continuation.StrideMellinDilation
public import TDCSG.Continuation.RationalRow
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Periodic Dirichlet series and their geometric kernels

The coefficients run through the positive indices 1 to N. We use the same continuation
as the stride matrices. A value at a pole is only used after clearing that pole.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Finset
open scoped Topology

namespace TDCSG.Continuation.RealJet

open StrideMellin

variable {N d : ℕ} [NeZero N] {a b : ZMod N → ℂ} {s : ℂ} {σ : ℝ}

/-- Numerator after extracting one power of the generating variable. -/
def numerator (a : ZMod N → ℂ) : ℂ[X] :=
  ∑ i ∈ range N, C (a (↑(i + 1 : ℕ))) * X ^ i

/-- The extracted power lowers the degree below the period. -/
theorem degree_lt (a : ZMod N → ℂ) : (numerator a).natDegree < N := by
  have hN := NeZero.pos N
  suffices (numerator a).natDegree ≤ N - 1 by omega
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le ..).trans ?_
  rw [natDegree_X_pow]
  have := mem_range.mp hi
  omega

omit [NeZero N] in
/-- Recover each residue in the order of the positive indices. -/
theorem coefficient (a : ZMod N → ℂ) {i : ℕ} (hi : i < N) :
    (numerator a).coeff i = a (↑(i + 1 : ℕ)) := by
  simp only [numerator, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, Finset.mem_range,
    hi, ite_true]

/-- The final coefficient is the reading at stride zero. -/
theorem degree_last (ha : a 0 = 0) : (numerator a).natDegree ≤ N - 2 := by
  by_cases hz : numerator a = 0
  · simp [hz]
  have h := degree_lt a
  by_contra! he
  have hk : (numerator a).natDegree + 1 = N := by omega
  have hc := coefficient a h
  rw [hk, ZMod.natCast_self, ha, coeff_natDegree] at hc
  exact leadingCoeff_ne_zero.mpr hz hc

omit [NeZero N] in
/-- Evaluation at one is the complete period sum, including the last residue. -/
theorem numerator_one (a : ZMod N → ℂ) :
    (numerator a).eval 1 = ∑ i ∈ range N, a i := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  have he := (sum_range_succ (fun i : ℕ ↦ a i) N).symm.trans
    (sum_range_succ' (fun i : ℕ ↦ a i) N)
  rw [ZMod.natCast_self, Nat.cast_zero] at he
  exact (add_right_cancel he).symm

/-- The polynomial includes each residue once, including zero. -/
theorem of_numerator_zero (h : numerator a = 0) : a = 0 := by
  funext j
  have he := coefficient a (j - 1).val_lt
  simpa [h] using he.symm

private theorem hasSum_ray (a : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun i : ℕ ↦ a (↑(i + 1 : ℕ)) * Real.exp (-((i : ℝ) + 1) * t))
      (ray N (numerator a) t) := by
  let x : ℂ := Real.exp (-t)
  have hx : ‖x‖ < 1 := by
    rw [show x = (Real.exp (-t) : ℂ) by rfl, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr ht)
  have he := RationalRow.period_kernel a (dvd_refl N) hx
  have hd : 1 - x ^ N ≠ 0 := by
    simpa only [x, ofReal_sub, ofReal_one, ofReal_pow] using
      (ofReal_ne_zero.mpr (denominator_pos N ht).ne')
  have hf : ray N (numerator a) t = ThermalCover.kernel a x := by
    simp only [ray, weight, real_smul, ofReal_div, ofReal_sub, ofReal_one, ofReal_pow,
      numerator, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    change x / (1 - x ^ N) * RationalRow.block _ x N = _
    rw [div_mul_eq_mul_div, div_eq_iff hd, mul_comm (ThermalCover.kernel _ _)]
    exact he
  rw [hf]
  apply (ThermalCover.hasSum_kernel a hx).congr_fun
  intro i
  rw [show -((i : ℝ) + 1) * t = (↑(i + 1 : ℕ) : ℝ) * (-t) by push_cast; ring,
    Real.exp_nat_mul, ofReal_pow]

/-- The Mellin identity in the region of absolute summability. -/
theorem ray_mellin (a : ZMod N → ℂ) (hs : 1 < s.re) :
    mellin (ray N (numerator a)) s = Gamma s * series a s := by
  have ha := hasSum_series a hs
  have hm := hasSum_mellin (p := fun i : ℕ ↦ (i : ℝ) + 1)
    (a := fun i : ℕ ↦ a (↑(i + 1 : ℕ))) (fun _ ↦ Or.inr (by positivity))
    (zero_lt_one.trans hs) (fun _ ht ↦ hasSum_ray a ht) (by
      refine ha.summable.norm.congr fun i ↦ ?_
      rw [norm_div, ← norm_cpow_eq_rpow_re_of_pos (show 0 < (i : ℝ) + 1 by positivity),
        ofReal_add, ofReal_natCast, ofReal_one])
  exact hm.unique ((ha.mul_left _).congr_fun fun i ↦ by
    rw [ofReal_add, ofReal_natCast, ofReal_one, mul_div_assoc])

/-- The gamma factor is holomorphic on the open right half-plane. -/
theorem gamma_analytic : AnalyticOnNhd ℂ Gamma {s | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦
    (differentiableAt_Gamma _ ?_).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)
  intro n he
  have h := congrArg Complex.re he
  simp only [neg_re, natCast_re] at h
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) (h ▸ (show 0 < s.re from hs))

/-- The periodic continuation is holomorphic off its possible pole. -/
theorem series_analytic (a : ZMod N → ℂ) (hs : s ≠ 1) :
    AnalyticAt ℂ (series a) s :=
  PeriodicSeries.analyticAt_extension (NeZero.pos N) (periodic a) (.inr hs)

/-- Agreement of germs is all that is needed to transfer a jet, including at a removable
point. The analytic multiplier may even vanish. -/
theorem jet_mul {F G H : ℂ → ℂ} (hF : AnalyticAt ℂ F s) (hG : AnalyticAt ℂ G s)
    (he : H =ᶠ[𝓝 s] F * G) (hj : ∀ j < d, iteratedDeriv j G s = 0) :
    ∀ j < d, iteratedDeriv j H s = 0 := by
  intro j hj'
  rw [he.iteratedDeriv_eq, iteratedDeriv_mul hF.contDiffAt hG.contDiffAt]
  exact sum_eq_zero fun i _ ↦ by rw [hj (j - i) (by omega), mul_zero]

/-- Jets of two arbitrary continued rows subtract off the pole. -/
theorem difference_jet (hs : s ≠ 1)
    (hj : ∀ j < d, iteratedDeriv j (series a) s = iteratedDeriv j (series b) s) :
    ∀ j < d, iteratedDeriv j (series (a - b)) s = 0 := by
  have hc := (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h₁ : AnalyticOnNhd ℂ (series (a - b)) ({1}ᶜ : Set ℂ) :=
    fun _ hz ↦ series_analytic _ hz
  have h₂ : AnalyticOnNhd ℂ (fun z ↦ series a z - series b z) ({1}ᶜ : Set ℂ) :=
    fun _ hz ↦ (series_analytic a hz).fun_sub (series_analytic b hz)
  have he := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc (z₀ := 2) (by simp) (by
    filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact (hasSum_series _ hz).unique (((hasSum_series a hz).sub
      (hasSum_series b hz)).congr_fun fun i ↦ by rw [Pi.sub_apply, sub_div]))
  have he' := he.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hs)
  intro j h
  rw [he'.iteratedDeriv_eq, iteratedDeriv_fun_sub (series_analytic _ hs).contDiffAt
    (series_analytic _ hs).contDiffAt, hj j h, sub_self]

/-- A full period of jet data determines an arbitrary periodic table to the right of one. -/
theorem above_one (hs : 1 < σ)
    (hj : ∀ j < N, iteratedDeriv j (series a) (σ : ℂ) = iteratedDeriv j (series b) (σ : ℂ)) :
    a = b := by
  have hn : (σ : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  apply sub_eq_zero.mp
  apply of_numerator_zero
  apply ray_unique N hs (degree_lt _)
  apply jet_mul (gamma_analytic _ (zero_lt_one.trans hs)) (series_analytic _ hn)
    _ (difference_jet hn hj)
  filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
    (show 1 < (σ : ℂ).re from hs)] with z hz
  exact ray_mellin _ hz

end TDCSG.Continuation.RealJet

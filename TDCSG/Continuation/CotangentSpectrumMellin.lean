/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.CotangentSpectrum
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Mellin integration of the marked spin reading

The exponential partial sums admit a bound uniform in the cutoff. It applies
even at the left end of the Mellin strip, where the ungrouped absolute series
does not supply an integrable majorant.
-/

@[expose] public section

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped Real Topology

namespace TDCSG.Continuation.CotangentSpectrum

noncomputable section

open SpinGerm ThermalCover

variable {N : ℕ} [NeZero N]

/-- The decay rate in the thermal kernel on the lower imaginary ray. -/
def decay (N : ℕ) : ℝ := 2 * π / N

theorem decay_pos (N : ℕ) [NeZero N] : 0 < decay N :=
  div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (NeZero.pos N))

/-- The exponential summand with the Gauss factor kept outside the sum. -/
def expTerm (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) : ℂ :=
  χ (↑(n + 1) : ZMod N) * Real.exp (-(decay N * ((n : ℝ) + 1) * u))

/-- A primitive character of level above one is nontrivial. -/
theorem primitive_ne_one {χ : DirichletCharacter ℂ N} (hN : 1 < N)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  exact hN.ne' (hχ.symm.trans (DirichletCharacter.eq_one_iff_conductor_eq_one.mp h))

private theorem norm_weighted_sum_le {a : ℕ → ℂ} {w : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ K, ‖∑ n ∈ range K, a n‖ ≤ C)
    (hw : Antitone w) (hw₀ : ∀ n, 0 ≤ w n) (K : ℕ) :
    ‖∑ n ∈ range K, (w n : ℂ) * a n‖ ≤ C * w 0 := by
  cases K with
  | zero => simpa using mul_nonneg hC (hw₀ 0)
  | succ K =>
    have hab := sum_range_by_parts (fun n : ℕ ↦ (w n : ℂ)) a (K + 1)
    simp only [Nat.add_sub_cancel, smul_eq_mul, ← ofReal_sub] at hab
    rw [hab]
    have hd (i : ℕ) : w (i + 1) ≤ w i := hw (Nat.le_succ i)
    calc
      _ ≤ ‖(w K : ℂ) * ∑ n ∈ range (K + 1), a n‖ +
          ∑ n ∈ range K, ‖((w (n + 1) - w n : ℝ) : ℂ) * ∑ j ∈ range (n + 1), a j‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ w K * C + ∑ n ∈ range K, (w n - w (n + 1)) * C := by
        apply add_le_add
        · rw [norm_mul, norm_real, Real.norm_of_nonneg (hw₀ K)]
          exact mul_le_mul_of_nonneg_left (ha _) (hw₀ _)
        · refine sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (hd n)), neg_sub]
          exact mul_le_mul_of_nonneg_left (ha _) (sub_nonneg.mpr (hd n))
      _ = _ := by
        have ht : ∑ n ∈ range K, (w n - w (n + 1)) = w 0 - w K := by
          simp only [sum_sub_distrib]
          have h := (sum_range_succ w K).symm.trans (sum_range_succ' w K)
          linarith
        rw [← sum_mul, ht]
        ring

/-- A uniform estimate for all ordered exponential truncations. -/
theorem exp_partial_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {u : ℝ}
    (hu : 0 ≤ u) (K : ℕ) :
    ‖∑ n ∈ range K, expTerm χ u n‖ ≤ (N : ℝ) * Real.exp (-(decay N * u)) := by
  have hw : Antitone (fun n : ℕ ↦ Real.exp (-(decay N * ((n : ℝ) + 1) * u))) := by
    intro x y hxy
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr hxy) 1) (decay_pos N).le) hu)
  simpa only [expTerm, mul_comm (χ _), Nat.cast_zero, zero_add, mul_one] using
    norm_weighted_sum_le (Nat.cast_nonneg N) (norm_character_partial_sum_le χ hχ)
      hw (fun _ ↦ (Real.exp_pos _).le) K

private theorem hasSum_expTerm (χ : DirichletCharacter ℂ N) {u : ℝ} (hu : 0 < u) :
    HasSum (expTerm χ u) (kernel (χ : ZMod N → ℂ) (exp (-2 * π * u / N))) := by
  have hx : ‖exp (-2 * π * (u : ℂ) / N)‖ < 1 := by
    rw [← phase_imaginary]
    exact phase_lt_one N hu
  apply (hasSum_kernel (χ : ZMod N → ℂ) hx).congr_fun
  intro n
  rw [expTerm, ← exp_nat_mul, ofReal_exp]
  congr 2
  push_cast [decay]
  ring

private theorem exp_integrable {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Real.exp (-(a * u))) (Ioi 0) := by
  have hg : MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s := by
    simpa only [MellinConvergent, smul_eq_mul, mul_comm] using GammaIntegral_convergent hs
  simpa only [MellinConvergent, smul_eq_mul] using
    (MellinConvergent.comp_mul_left ha).mpr hg

private theorem exp_majorant {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ u ^ (s.re - 1) * Real.exp (-(a * u))) (Ioi 0) := by
  apply (exp_integrable ha hs).norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem exp_integral (χ : DirichletCharacter ℂ N) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∫ u : ℝ in Ioi 0, (u : ℂ) ^ (s - 1) * expTerm χ u n) =
      (decay N : ℂ)⁻¹ ^ s * Gamma s * (χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s) := by
  let a := decay N * ((n : ℝ) + 1)
  have hd := decay_pos N
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have ha : 0 < a := mul_pos hd hn
  have hx : (a : ℂ)⁻¹ ^ s = (decay N : ℂ)⁻¹ ^ s / ((n : ℂ) + 1) ^ s := by
    rw [← ofReal_inv, show a⁻¹ = (decay N)⁻¹ / ((n : ℝ) + 1) by simp [a, div_eq_mul_inv, mul_comm],
      ofReal_div, div_cpow_ofReal_nonneg (inv_nonneg.mpr hd.le) hn.le, ofReal_inv, ofReal_add,
      ofReal_natCast, ofReal_one]
  calc
    _ = χ (↑(n + 1) : ZMod N) *
        (∫ u : ℝ in Ioi 0, (u : ℂ) ^ (s - 1) * exp (-(a * u))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [expTerm, ofReal_exp]
      simp only [a, ofReal_neg, ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one]
      ring
    _ = _ := by
      rw [integral_cpow_mul_exp_neg_mul_Ioi hs ha, one_div, hx]
      ring

/-- The thermal kernel on the lower imaginary ray, before the Gauss scaling. -/
def thermal (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  kernel (χ : ZMod N → ℂ) (exp (-2 * π * u / N))

private theorem thermal_continuousOn (χ : DirichletCharacter ℂ N) :
    ContinuousOn (thermal χ) (Ioi 0) := by
  intro u hu
  have hx : ‖exp (-2 * π * (u : ℂ) / N)‖ < 1 := by
    rw [← phase_imaginary]
    exact phase_lt_one N hu
  let g (t : ℝ) := exp (-2 * π * (t : ℂ) / N)
  have hg : ContinuousAt g u := by dsimp [g]; fun_prop
  have hf : ContinuousAt (kernel (χ : ZMod N → ℂ)) (g u) :=
    (kernel_analytic (χ : ZMod N → ℂ) hx).continuousAt
  exact (hf.comp hg).continuousWithinAt

private theorem thermal_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {u : ℝ} (hu : 0 < u) :
    ‖thermal χ u‖ ≤ (N : ℝ) * Real.exp (-(decay N * u)) :=
  le_of_tendsto (hasSum_expTerm χ hu).tendsto_sum_nat.norm
    (Eventually.of_forall (exp_partial_bound χ hχ hu.le))

private theorem thermal_mellin_data (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (thermal χ) (Ioi 0) ∧
      thermal χ =O[atTop] (fun u ↦ Real.exp (-(decay N * u))) ∧
      thermal χ =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨(thermal_continuousOn χ).locallyIntegrableOn measurableSet_Ioi, ?_, ?_⟩
  · refine IsBigO.of_bound N ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using thermal_bound χ hχ hu
  · refine IsBigO.of_bound N ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [norm_one, mul_one]
    exact (thermal_bound χ hχ hu).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (decay_pos N).le hu.le))))

private theorem thermal_mellin_limit (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun K : ℕ ↦ (decay N : ℂ)⁻¹ ^ s * Gamma s *
      ∑ n ∈ range K, χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 (mellin (thermal χ) s)) := by
  let f (K : ℕ) (u : ℝ) := (u : ℂ) ^ (s - 1) * ∑ n ∈ range K, expTerm χ u n
  have hf K : ContinuousOn (f K) (Ioi 0) := by
    refine ContinuousOn.mul (fun u hu ↦ ?_) ?_
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (mem_Ioi.mp hu).ne')).continuousWithinAt
    · exact continuousOn_finsetSum _ fun n _ ↦ by unfold expTerm; fun_prop
  have ht := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi 0))
    (F := f) (f := fun u ↦ (u : ℂ) ^ (s - 1) * thermal χ u)
    (fun u ↦ (N : ℝ) * (u ^ (s.re - 1) * Real.exp (-(decay N * u))))
    (fun K ↦ (hf K).aestronglyMeasurable measurableSet_Ioi)
    ((exp_majorant (decay_pos N) hs).const_mul _)
    (fun K ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
      dsimp only [f]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]
      exact (mul_le_mul_of_nonneg_left (exp_partial_bound χ hχ hu.le K)
        (Real.rpow_nonneg hu.le _)).trans_eq (by ring))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      ((hasSum_expTerm χ hu).tendsto_sum_nat.const_mul _))
  have hfinite (K : ℕ) :
      (∫ u : ℝ in Ioi 0, f K u) =
        (decay N : ℂ)⁻¹ ^ s * Gamma s *
          ∑ n ∈ range K, χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s := by
    simp only [f, mul_sum]
    rw [integral_finsetSum]
    · exact sum_congr rfl fun n _ ↦ exp_integral χ n hs
    · intro n _
      simp_rw [expTerm, mul_left_comm ((↑(_ : ℝ) : ℂ) ^ (s - 1))]
      exact (exp_integrable (mul_pos (decay_pos N) (by positivity)) hs).const_mul _
  simp only [mellin, smul_eq_mul]
  exact ht.congr hfinite

/-- The Dirichlet value obtained from the exponential Mellin integral. On the
right half-plane it is the ordinary partial-sum limit for every nontrivial character. -/
def ordinaryL (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  mellin (thermal χ) s / ((decay N : ℂ)⁻¹ ^ s * Gamma s)

private theorem mellin_factor_ne_zero {s : ℂ} (hs : 0 < s.re) :
    (decay N : ℂ)⁻¹ ^ s * Gamma s ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (inv_ne_zero
    (ofReal_ne_zero.mpr (decay_pos N).ne')))) (Gamma_ne_zero_of_re_pos hs)

/-- The ordinary Dirichlet series converges on the right half-plane by the
exponential Mellin argument alone. -/
theorem ordinary_dirichlet_limit (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ range K, χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 (ordinaryL χ s)) := by
  let c : ℂ := (decay N : ℂ)⁻¹ ^ s * Gamma s
  have hc : c ≠ 0 := mellin_factor_ne_zero hs
  have ht := (thermal_mellin_limit χ hχ hs).const_mul c⁻¹
  change Tendsto
    (fun K : ℕ ↦ c⁻¹ * (c * ∑ n ∈ range K, χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ s))
    atTop (𝓝 (c⁻¹ * mellin (thermal χ) s)) at ht
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul, ordinaryL, div_eq_inv_mul] using ht

/-- The ordinary Dirichlet partial-sum limit is holomorphic on its right half-plane. -/
theorem ordinaryL_analyticOn (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    AnalyticOnNhd ℂ (ordinaryL χ) {s | 0 < s.re} := by
  obtain ⟨hc, ht, hb⟩ := thermal_mellin_data χ hχ
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) (isOpen_lt continuous_const continuous_re)
  have hm := mellin_differentiableAt_of_isBigO_rpow_exp (b := 0) (decay_pos N) hc
    (by simpa only [neg_mul] using ht) (by simpa only [neg_zero, Real.rpow_zero] using hb) hs
  have hg := differentiableAt_Gamma s fun n hn ↦ by
    have hr := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hr
    change 0 < s.re at hs
    rw [hr] at hs
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hs
  have hd : DifferentiableAt ℂ (fun z : ℂ ↦ (decay N : ℂ)⁻¹ ^ z * Gamma z) s :=
    (differentiableAt_id.const_cpow (Or.inl
      (inv_ne_zero (ofReal_ne_zero.mpr (decay_pos N).ne')))).mul hg
  exact (hm.div hd (mellin_factor_ne_zero (N := N) hs)).differentiableWithinAt

/-- Exponential Mellin evaluation using the ordinary Dirichlet partial-sum limit. -/
theorem signal_mellin_exp_ordinary (χ : DirichletCharacter ℂ N) (hN : 1 < N)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (signal χ) s
      (residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * Gamma s * ordinaryL χ⁻¹ s) := by
  have hi := primitive_ne_one hN hχ.inv
  obtain ⟨hc, ht, hb⟩ := thermal_mellin_data χ⁻¹ hi
  have hm := mellinConvergent_of_isBigO_rpow_exp (b := 0) (decay_pos N) hc
    (by simpa only [neg_mul] using ht)
    (by simpa only [neg_zero, Real.rpow_zero] using hb) hs
  refine ⟨?_, ?_⟩
  · change MellinConvergent (fun u ↦ residue χ (-1) • thermal χ⁻¹ u) s
    exact hm.const_smul (residue χ (-1))
  · change mellin (fun u ↦ residue χ (-1) • thermal χ⁻¹ u) s = _
    rw [mellin_const_smul, smul_eq_mul, ordinaryL]
    let c : ℂ := (decay N : ℂ)⁻¹ ^ s * Gamma s
    calc
      _ = residue χ (-1) * (c * (mellin (thermal χ⁻¹) s / c)) := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _
          (show c ≠ 0 from mellin_factor_ne_zero (N := N) hs)]
      _ = _ := by dsimp [c]; ring


end

end TDCSG.Continuation.CotangentSpectrum

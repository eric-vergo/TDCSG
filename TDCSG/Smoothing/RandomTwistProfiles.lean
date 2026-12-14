/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RandomTwist
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Exterior potential of a squared-radius logistic twist -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace TDCSG.Smoothing.RandomTwist

/-- The signed angular speed in radians as a function of squared radius. -/
noncomputable def logisticVelocity (σ : ℝ) (n : ℕ) (R h v : ℝ) : ℝ :=
  (2 * Real.pi * σ / n) / (1 + Real.exp ((v - R ^ 2) / h))

/-- The signed exterior potential, normalized to tend to zero at infinity. -/
noncomputable def logisticPotential (σ : ℝ) (n : ℕ) (R h v : ℝ) : ℝ :=
  h * (2 * Real.pi * σ / n) * Real.log (1 + Real.exp ((R ^ 2 - v) / h))

theorem logisticVelocity_sq (σ : ℝ) (n : ℕ) (R h r : ℝ) :
    logisticVelocity σ n R h (r ^ 2) =
      2 * Real.pi * logisticTurns (· ^ 2) σ n R h r := by
  rw [logisticVelocity, logisticTurns, div_div, mul_div_assoc]

theorem logisticVelocity_eq_exp (σ : ℝ) (n : ℕ) (R h v : ℝ) :
    logisticVelocity σ n R h v = (2 * Real.pi * σ / n) *
      Real.exp ((R ^ 2 - v) / h) / (1 + Real.exp ((R ^ 2 - v) / h)) := by
  rw [logisticVelocity, ← neg_sub, neg_div, Real.exp_neg]
  have he := Real.exp_pos ((R ^ 2 - v) / h)
  field_simp
  ring

/-- The derivative of the potential is the negative of the actual angular velocity. -/
theorem hasDerivAt_logisticPotential (σ : ℝ) (n : ℕ) (R : ℝ) {h : ℝ} (hh : h ≠ 0) (v : ℝ) :
    HasDerivAt (logisticPotential σ n R h) (-logisticVelocity σ n R h v) v := by
  have hd := (((hasDerivAt_const v (R ^ 2)).sub (hasDerivAt_id v)).div_const h).exp
  have hl := (hd.const_add 1).log (by positivity : 1 + Real.exp ((R ^ 2 - v) / h) ≠ 0)
  convert hl.const_mul (h * (2 * Real.pi * σ / n)) using 1
  · rfl
  · rw [logisticVelocity_eq_exp]
    simp only [zero_sub, id_eq, Pi.sub_apply]
    field_simp

private theorem tendsto_exp_sq_sub_div (R : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun v ↦ Real.exp ((R ^ 2 - v) / h)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  refine (tendsto_div_const_atBot_of_pos hh).mpr ?_
  rw [← tendsto_neg_atTop_iff]
  simp only [neg_sub]
  exact tendsto_atTop_add_const_right atTop (-(R ^ 2)) tendsto_id |>.congr' (by
    filter_upwards with v
    simp [sub_eq_add_neg])

/-- The signed potential vanishes at infinity. -/
theorem tendsto_logisticPotential (σ : ℝ) (n : ℕ) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (logisticPotential σ n R h) atTop (𝓝 0) := by
  have hl := (tendsto_exp_sq_sub_div R hh).const_add (1 : ℝ)
  have hlog := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp (by simpa using hl)
  change Tendsto (fun v ↦ h * (2 * Real.pi * σ / n) *
    Real.log (1 + Real.exp ((R ^ 2 - v) / h))) atTop (𝓝 0)
  simpa [Function.comp_apply] using hlog.const_mul (h * (2 * Real.pi * σ / n))

/-- The potential is the integral of signed angular velocity from the given
squared radius to infinity. -/
theorem integral_Ioi_logisticVelocity (σ : ℝ) (n : ℕ) (R v : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ x in Ioi v, logisticVelocity σ n R h x) = logisticPotential σ n R h v := by
  have hd := hasDerivAt_logisticPotential σ n R hh.ne'
  have ht := tendsto_logisticPotential σ n R hh
  by_cases hs : 0 ≤ σ
  · have hd' (x : ℝ) (_hx : x ∈ Ici v) :
        HasDerivAt (-logisticPotential σ n R h) (logisticVelocity σ n R h x) x := by
      simpa only [neg_neg] using (hd x).neg
    have ht' : Tendsto (-logisticPotential σ n R h) atTop (𝓝 0) := by
      have hn := ht.neg
      rw [neg_zero] at hn
      exact hn.congr' (Eventually.of_forall fun x ↦
        (Pi.neg_apply (logisticPotential σ n R h) x).symm)
    simpa [Pi.neg_apply] using integral_Ioi_of_hasDerivAt_of_nonneg' hd'
      (fun x _ ↦ by unfold logisticVelocity; positivity) ht'
  · have hs' : σ ≤ 0 := le_of_not_ge hs
    have hi := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x (_hx : x ∈ Ici v) ↦ hd x) (fun x _ ↦ by
        refine neg_nonneg.mpr ?_
        unfold logisticVelocity
        exact div_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs')
            (Nat.cast_nonneg _)) (by positivity)) ht
    rw [integral_neg, zero_sub, neg_inj] at hi
    exact hi

/-- Multiplying the angular speed by the reciprocal of its exponential tail
exhibits the signed leading coefficient and inverse-width decay rate. -/
theorem tendsto_exp_mul_logisticVelocity (σ : ℝ) (n : ℕ) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun v ↦ Real.exp (v / h) * logisticVelocity σ n R h v) atTop
      (𝓝 (2 * Real.pi * σ / n * Real.exp (R ^ 2 / h))) := by
  have hden : Tendsto (fun v ↦ 1 + Real.exp ((R ^ 2 - v) / h)) atTop (𝓝 1) := by
    simpa using (tendsto_exp_sq_sub_div R hh).const_add (1 : ℝ)
  have ht := tendsto_const_nhds.div hden one_ne_zero
    (a := 2 * Real.pi * σ / n * Real.exp (R ^ 2 / h))
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards with v
  rw [Pi.div_apply, logisticVelocity_eq_exp, ← mul_div_assoc, mul_left_comm, ← Real.exp_add,
    sub_div]
  congr 3
  ring

end TDCSG.Smoothing.RandomTwist

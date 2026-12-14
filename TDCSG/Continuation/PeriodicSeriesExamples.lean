/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeriesPath

/-!
# Finite values and tests for periodic continuation

Check the sign of the first two boundary terms and the negative integer
truncation. A signed readout of third roots gives a real zero in the strip.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

/-- The nonprincipal character modulo three in residue notation. -/
def chiThree (n : ℕ) : ℂ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Read minus one at unity, and plus one at the other third roots. -/
def control (n : ℕ) : ℂ := if 3 ∣ n then -1 else 1

/-- The real argument where the control vanishes. -/
def controlPoint : ℝ := Real.log 2 / Real.log 3

private theorem rising_neg_nat (d : ℕ) : rising (d + 1) (-(d : ℂ)) = 0 := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    rw [rising, Nat.cast_succ, show -((d : ℂ) + 1) + 1 = -(d : ℂ) by ring, ih, mul_zero]

theorem delta_neg_nat (d : ℕ) {x : ℝ} (hx : 0 < x) :
    delta (d + 1) (-(d : ℂ)) x = 0 := by
  have h := norm_delta_le (d + 1) (-(d : ℂ)) hx (by simp)
  simpa [rising_neg_nat] using h

/-- At each nonpositive integer the finite formula has exactly the order used
by the orbit determinant experiment. Use one extra difference for convergence. -/
theorem entire_neg_nat (ha : Centered q a) (d : ℕ) :
    entire q a (-(d : ℂ)) = boundary q a (d + 1) (-(d : ℂ)) := by
  rw [entire_eq_chart ha (k := d + 1 + 1) (by simp)]
  have hz (n : ℕ) : delta (d + 1 + 1) (-(d : ℂ)) (n + 1) = 0 := by
    rw [delta, delta_neg_nat d (by positivity), delta_neg_nat d (by positivity), sub_self]
  unfold chart boundary series
  rw [sum_range_succ, delta_neg_nat d zero_lt_one]
  simp [hz]

theorem chiThree_centered : Centered 3 chiThree := by
  refine ⟨by decide, fun n ↦ ?_, ?_⟩
  · simp [chiThree, Nat.add_mod_right]
  · norm_num [chiThree, sum_range_succ]

theorem chiThree_zero : entire 3 chiThree 0 = 1 / 3 := by
  have h := entire_neg_nat chiThree_centered 0
  norm_num [boundary, sum_range_succ, primitive, accum, chiThree, delta] at h
  exact h

private theorem ones_periodic : Function.Periodic (fun _ ↦ (1 : ℂ)) 1 := fun _ ↦ rfl

/-- Binary regularization of the constant sequence gives the alternating series. -/
theorem alternating (n : ℕ) :
    sieve 2 (fun _ ↦ 1) n = if 2 ∣ n then -1 else 1 := by
  simp only [sieve]
  split <;> norm_num

theorem alternating_neg_one : numerator 2 1 (fun _ ↦ 1) (-1) = 1 / 4 := by
  have h := entire_neg_nat (centered_sieve (by decide : 0 < 2) (by decide) ones_periodic) 1
  norm_num [boundary, sum_range_succ, Function.iterate_succ_apply', primitive, accum,
    alternating, delta] at h
  unfold numerator
  exact h

/-- The value of the constant-coefficient continuation, without invoking a zeta
value theorem. -/
theorem constant_neg_one : quotient 1 (fun _ ↦ 1) (-1) = -1 / 12 := by
  have hf : factor 2 (-1) = -3 := by
    rw [factor, show 1 - (-1 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  rw [quotient_eq (by decide : 0 < 2) (by decide) ones_periodic (by rw [hf]; norm_num),
    alternating_neg_one, hf]
  norm_num

theorem control_periodic : Function.Periodic control 3 := by
  intro n
  simp only [control, ← Nat.dvd_add_iff_left (dvd_refl 3)]

theorem control_not_multiplicative : control 9 ≠ control 3 ^ 2 := by
  norm_num [control]

theorem controlPoint_mem : 1 / 2 < controlPoint ∧ controlPoint < 1 := by
  have h := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  rw [controlPoint, lt_div_iff₀ h, div_lt_iff₀ h, one_mul]
  refine ⟨?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  have h' := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 * 2)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h'
  linarith

private theorem control_series (hs : 1 < s.re) :
    3 * series 0 control s = (1 + 2 * factor 3 s) * series 0 (fun _ ↦ 1) s := by
  have hb := show 0 < (3 : ℕ) by decide
  have ho := show 0 < (1 : ℕ) by decide
  have h := (summable_series ho ones_periodic (s := s) (k := 0) (by simpa)).hasSum
  have h' := (summable_series hb control_periodic (s := s) (k := 0) (by simpa)).hasSum
  have hc := centered_sieve hb ho ones_periodic
  have h₃ : HasSum (fun n : ℕ ↦ sieve 3 (fun _ ↦ 1) (n + 1) * delta 0 s (n + 1))
      (factor 3 s * series 0 (fun _ ↦ 1) s) := by
    rw [← numerator_eq hb ho ones_periodic hs, numerator, entire_eq_series hc hs]
    exact (summable_series hc.pos hc.periodic (by simpa)).hasSum
  rw [add_mul, one_mul, mul_assoc]
  refine (h'.mul_left 3).unique ((h.add (h₃.mul_left 2)).congr_fun ?_)
  intro n
  simp only [control, sieve, Nat.cast_ofNat]
  split <;> ring

/-- The identity for the readout holds over the entire plane after clearing
the common possible pole. -/
theorem cleared_control (s : ℂ) :
    3 * cleared 3 control s = (1 + 2 * factor 3 s) * cleared 1 (fun _ ↦ 1) s := by
  have h₁ : AnalyticOnNhd ℂ (fun w ↦ 3 * cleared 3 control w) univ :=
    fun w _ ↦ analyticAt_const.mul (analyticAt_cleared (by decide) control_periodic w)
  have h₂ : AnalyticOnNhd ℂ (fun w ↦ (1 + 2 * factor 3 w) * cleared 1 (fun _ ↦ 1) w) univ :=
    fun w _ ↦ (analyticAt_const.add (analyticAt_const.mul
      (analyticAt_factor (by decide : 0 < 3) w))).mul
        (analyticAt_cleared (by decide) ones_periodic w)
  refine congrFun (h₁.eq_of_eventuallyEq h₂ (z₀ := 2) ?_) s
  have hs : 1 < (2 : ℂ).re := by norm_num
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hs]
    with w hw
  have hne : w ≠ 1 := by rintro rfl; simp at hw
  simp only [cleared, ite_eq_right hne, quotient_eq_series (by decide) control_periodic hw,
    quotient_eq_series (by decide) ones_periodic hw]
  rw [mul_left_comm, control_series hw, mul_left_comm]

private theorem factor_controlPoint : factor 3 controlPoint = -1 / 2 := by
  have h : Complex.log 3 ≠ 0 := by
    have he := Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
    simpa [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3)] using he
  have hp : (controlPoint : ℂ) = Complex.log 2 / Complex.log 3 := by
    simp [controlPoint, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3)]
  rw [factor, hp, Nat.cast_ofNat, Complex.cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
    mul_sub, mul_one, mul_div_cancel₀ _ h, Complex.exp_sub, Complex.exp_log (by norm_num),
    Complex.exp_log (by norm_num)]
  ring

/-- This periodic readout has a real zero strictly to the right of the midline. -/
theorem control_zero : quotient 3 control controlPoint = 0 := by
  have hn := Complex.ofReal_ne_one.mpr controlPoint_mem.2.ne
  have h := cleared_control controlPoint
  rw [factor_controlPoint, cleared, ite_eq_right hn] at h
  have hw : 3 * ((controlPoint : ℂ) - 1) * quotient 3 control controlPoint = 0 := by
    rw [mul_assoc, h]
    ring
  exact (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn))

end

end TDCSG.Continuation.PeriodicSeries

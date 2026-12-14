/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassificationPhase

/-!
# Two series from the same normalized clock

The six-bin midpoint is counted twice in the ordinary numerator. On
Dirichlet continuation it produces one extra factor at three.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

open Real Finset PeriodicSeries ReturnResolvent

variable {q : ℕ} {c : ℕ → ℝ} {v s : ℂ}

/-- Ordinary kernels of the primitive rows, with the midpoint divided by two. -/
def primitiveKernel (q : ℕ) (v : ℂ) : ℂ :=
  if q = 10 then kernel 10 1 v + kernel 10 3 v
  else if q = 12 then kernel 12 1 v + kernel 12 5 v
  else (if q = 2 then (2 : ℂ) else 1)⁻¹ * kernel q 1 v

theorem PrimitiveSize.hasSum (hs : PrimitiveSize q) (hv : ‖v‖ < 1) :
    HasSum (fun n ↦ (row q n : ℂ) * v ^ n) (primitiveKernel q v) := by
  simp only [row_eq_cuts (Or.inl hs), Complex.ofReal_intCast, cuts, primitiveKernel]
  split_ifs with h₁ h₂ h₃
  · exact hasSum_modTwenty hv
  · exact hasSum_modTwentyFour hv
  · subst q
    simpa using hasSum_singleCoefficient (q := 2) le_rfl hv
  · have hq := hs.table.size
    simpa [h₃] using hasSum_singleCoefficient hq hv

theorem ReciprocalTable.centered (ht : ReciprocalTable q c) :
    Centered (2 * q) (fun n ↦ (c n : ℂ)) := by
  have hq := ht.size
  refine ⟨by omega, fun n ↦ congrArg Complex.ofReal (ht.period n), ?_⟩
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  exact sum_eq_zero fun n _ ↦ by rw [add_comm q, ht.add, Complex.ofReal_neg, add_neg_cancel]

theorem ReciprocalTable.analytic (ht : ReciprocalTable q c) (s : ℂ) :
    AnalyticAt ℂ (extension (2 * q) (fun n ↦ (c n : ℂ))) s :=
  analyticAt_extension ht.centered.pos ht.centered.periodic
    (.inl (by rw [mean, ht.centered.total, zero_div]))

/-- The six-bin ordinary generating function at every contracting argument. -/
theorem hasSum_twelve (hv : ‖v‖ < 1) :
    HasSum (fun n ↦ (twelve n : ℂ) * v ^ n)
      ((v + (↑(√3 : ℝ) - 1) * v ^ 3 + v ^ 5) / (1 + v ^ 6)) := by
  have hc := twelve_table.centered
  have h := hasSum_table hc.pos hc.periodic hv
  have hn : (∑ n ∈ range (2 * 6), (twelve n : ℂ) * v ^ n) =
      (v + (↑(√3 : ℝ) - 1) * v ^ 3 + v ^ 5) * (1 - v ^ 6) := by
    norm_num [sum_range_succ, twelve, chi, singleCoefficient, Physics.ReturnClock.alternating]
    ring
  have hd : 1 - v ^ (2 * 6) = (1 + v ^ 6) * (1 - v ^ 6) := by ring
  rw [hn, hd, mul_div_mul_right _ _ (one_sub_pow_ne_zero (by decide) hv)] at h
  exact h

/-- Extra Dirichlet factor supplied by the six-bin midpoint. -/
def correction (s : ℂ) : ℂ := 1 + ↑(√3 : ℝ) * (3 : ℂ) ^ (-s)

theorem chi_eq_row (n : ℕ) : chi n = row 2 n :=
  (row_eq_cuts (q := 2) (by unfold PrimitiveSize; omega) n).symm

private theorem chi_centered : Centered 4 (fun n ↦ (chi n : ℂ)) := by
  simp only [chi_eq_row]
  exact (show PrimitiveSize 2 from .inl rfl).table.centered

private theorem correction_series (hs : 1 < s.re) :
    series 0 (fun n ↦ (twelve n : ℂ)) s = correction s * series 0 (fun n ↦ (chi n : ℂ)) s := by
  let a : ℕ → ℂ := fun n ↦ chi n
  have hb : 0 < (3 : ℕ) := by decide
  have hc : Centered 4 a := chi_centered
  have ht := twelve_table.centered
  have hd := centered_sieve hb hc.pos hc.periodic
  have h := (summable_series hc.pos hc.periodic (s := s) (k := 0) (by simpa)).hasSum
  have h' := (summable_series ht.pos ht.periodic (s := s) (k := 0) (by simpa)).hasSum
  have h₃ : HasSum (fun n : ℕ ↦ sieve 3 a (n + 1) * delta 0 s (n + 1))
      (factor 3 s * series 0 a s) := by
    rw [← numerator_eq hb hc.pos hc.periodic hs, numerator, entire_eq_series hd hs]
    exact (summable_series hd.pos hd.periodic (by simpa)).hasSum
  have he : correction s * series 0 a s =
      series 0 a s + ↑(√3 : ℝ) / 3 * (series 0 a s - factor 3 s * series 0 a s) := by
    rw [correction, factor, Nat.cast_ofNat, sub_eq_add_neg 1 s,
      Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.cpow_one]
    ring
  change _ = correction s * series 0 a s
  rw [he]
  refine h'.unique ((h.add ((h.sub h₃).mul_left _)).congr_fun ?_)
  intro n
  simp only [sieve, a, twelve_factor, Nat.cast_ofNat]
  split <;> push_cast <;> ring

/-- Entire factorization, including the value at one. -/
theorem twelve_extension (s : ℂ) :
    extension 12 (fun n ↦ (twelve n : ℂ)) s =
      correction s * extension 4 (fun n ↦ (chi n : ℂ)) s := by
  have h₁ : AnalyticOnNhd ℂ (extension 12 (fun n ↦ (twelve n : ℂ))) Set.univ :=
    fun z _ ↦ twelve_table.analytic z
  have h₂ : AnalyticOnNhd ℂ (fun z ↦ correction z * extension 4 (fun n ↦ (chi n : ℂ)) z)
      Set.univ := by
    intro z _
    have ha : AnalyticAt ℂ correction z := by
      unfold correction
      simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0)]
      exact analyticAt_const.add (analyticAt_const.mul
        (analyticAt_const.mul analyticAt_id.neg).cexp)
    exact ha.mul (analyticAt_extension chi_centered.pos chi_centered.periodic
      (.inl (by rw [mean, chi_centered.total, zero_div])))
  refine congrFun (h₁.eq_of_eventuallyEq h₂ (z₀ := 2) ?_) s
  have hs : 1 < (2 : ℂ).re := by norm_num
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hs] with z hz
  rw [extension_eq_series (by decide) twelve_table.centered.periodic hz,
    extension_eq_series (by decide) chi_centered.periodic hz, correction_series hz]

end

end TDCSG.Continuation.ReciprocalGrid

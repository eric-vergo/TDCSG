/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeriesBases
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The value at one and the possible simple pole

Ordinary partial sums for a centered coefficient converge at one. Applying this
to the sifted sequence identifies its value using a difference of harmonic sums.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

/-- Arithmetic mean over one period. -/
def mean (q : ℕ) (a : ℕ → ℂ) : ℂ := (∑ n ∈ range q, a n) / q

/-- Partial sums at one, in their ordinary order. -/
def sums (a : ℕ → ℂ) (N : ℕ) : ℂ := ∑ n ∈ range N, a (n + 1) / ((n : ℂ) + 1)

/-- Fill in the value at one after multiplying by the possible pole factor. -/
def cleared (q : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  if s = 1 then mean q a else (s - 1) * quotient q a s

private theorem sums_step (q : ℕ) (a : ℕ → ℂ) (N : ℕ) :
    sums a N = -primitive q a 0 +
      (∑ n ∈ range N, primitive q a (n + 1) * delta 1 1 (n + 1)) +
      primitive q a N / (N + 1) := by
  let f := fun n : ℕ ↦ primitive q a n / (n + 1)
  have h : sums a N = ∑ n ∈ range N,
      (primitive q a (n + 1) * delta 1 1 (n + 1) + (f (n + 1) - f n)) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← primitive_sub q a i]
    simp only [delta, Complex.cpow_neg_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, f, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  rw [h, sum_add_distrib, sum_range_sub]
  simp only [f, Nat.cast_zero, zero_add, div_one]
  ring

/-- At one, ordered partial sums converge even if the initial series is not
absolutely summable. -/
theorem tendsto_sums_one (ha : Centered q a) :
    Tendsto (sums a) atTop (𝓝 (entire q a 1)) := by
  have h := (summable_series ha.pos ha.next.periodic
    (k := 1) (s := 1) (by norm_num)).hasSum.tendsto_sum_nat
  have hzero : Tendsto (fun N : ℕ ↦ primitive q a N / (N + 1)) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := periodic_bound ha.pos ha.next.periodic
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1))
    intro N
    rw [norm_div, ← Nat.cast_add_one, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hC _) (by positivity)
  rw [entire_eq_chart ha (k := 1) (by norm_num)]
  have he : chart q a 1 1 = -primitive q a 0 + series 1 (primitive q a) 1 := by
    simp [chart, boundary, delta]
  rw [he]
  simpa only [add_zero, series] using
    ((tendsto_const_nhds (x := -primitive q a 0) |>.add h).add hzero).congr'
      (Eventually.of_forall (fun N ↦ (sums_step q a N).symm))

/-- A partial sum at a full block endpoint leaves precisely the last window
of ordinary coefficients. -/
theorem sums_sieve (hb : 0 < b) (a : ℕ → ℂ) (N : ℕ) :
    sums (sieve b a) (b * N) = sums a (b * N) - sums a N := by
  simp only [sums, sieve, sub_div, sum_sub_distrib, ite_div, zero_div]
  congr 1
  rw [← sum_filter]
  symm
  let j := fun n : ℕ ↦ (b * (n + 1)).pred
  have hj (n : ℕ) : j n + 1 = b * (n + 1) := Nat.succ_pred_eq_of_pos (by positivity)
  refine sum_bij (fun n _ ↦ j n) ?_ ?_ ?_ ?_
  · intro n hn
    refine mem_filter.mpr ⟨mem_range.mpr ?_, by rw [hj]; exact dvd_mul_right _ _⟩
    exact Nat.succ_le_iff.mp ((hj n).le.trans (Nat.mul_le_mul_left b (mem_range.mp hn)))
  · intro m _ n _ he
    exact Nat.succ.inj (Nat.mul_left_cancel hb (by rw [← hj m, ← hj n, he]))
  · intro m hm
    obtain ⟨hm, _ | n, he⟩ := mem_filter.mp hm
    · simp at he
    · refine ⟨n, mem_range.mpr ?_, Nat.succ.inj ((hj n).trans he.symm)⟩
      exact Nat.succ_le_iff.mp (Nat.le_of_mul_le_mul_left (he.ge.trans (mem_range.mp hm)) hb)
  · intro n _
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [← Nat.cast_add_one (j n), hj, Nat.mul_div_cancel_left _ hb, Nat.cast_mul,
      Nat.cast_add_one, mul_div_mul_left _ _ hb']

private theorem tendsto_multiples (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ b * N) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hb) tendsto_id

private theorem harmonic_window (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ (harmonic (b * N) : ℂ) - harmonic N) atTop (𝓝 (Real.log b : ℂ)) := by
  have h := Real.tendsto_harmonic_sub_log
  have he : Tendsto (fun N : ℕ ↦ (harmonic (b * N) : ℝ) - harmonic N) atTop
      (𝓝 (Real.log b)) := by
    have ht := ((h.comp (tendsto_multiples hb)).sub h).add_const (Real.log b)
    rw [sub_self, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [Function.comp_apply, Nat.cast_mul, Real.log_mul (by positivity : (b : ℝ) ≠ 0)
      (by positivity : (N : ℝ) ≠ 0)]
    ring
  simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_ratCast] using
    (Complex.continuous_ofReal.tendsto _).comp he

theorem centered_sub_mean (hq : 0 < q) (ha : Function.Periodic a q) :
    Centered q (fun n ↦ a n - mean q a) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨hq, fun n ↦ by rw [ha], by simp [sum_sub_distrib, mean, mul_div_cancel₀ _ hq']⟩

private theorem sums_sub_const (a : ℕ → ℂ) (c : ℂ) (N : ℕ) :
    sums (fun n ↦ a n - c) N = sums a N - c * harmonic N := by
  simp [sums, harmonic, sub_mul, sum_sub_distrib, mul_sum, div_eq_mul_inv]

/-- The numerator at one knows exactly the mean, including when it vanishes. -/
theorem numerator_one (hb : 0 < b) (hq : 0 < q) (ha : Function.Periodic a q) :
    numerator b q a 1 = mean q a * Real.log b := by
  have h := tendsto_sums_one (centered_sub_mean hq ha)
  have ht := ((h.comp (tendsto_multiples hb)).sub h).add ((harmonic_window hb).const_mul (mean q a))
  rw [sub_self, zero_add] at ht
  refine tendsto_nhds_unique
    ((tendsto_sums_one (centered_sieve hb hq ha)).comp (tendsto_multiples hb)) (ht.congr ?_)
  intro N
  simp only [Function.comp_apply, sums_sub_const, sums_sieve hb]
  ring

theorem factor_deriv (hb : 0 < b) : HasDerivAt (factor b) (Real.log b : ℂ) 1 := by
  have h := (((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_cpow
    (Or.inl (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne'))).const_sub 1
  simpa [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ b)] using! h

/-- The local numerator divided by the derivative quotient of the denominator
extends the product by the coordinate difference across the center. -/
theorem analyticAt_cleared (hq : 0 < q) (ha : Function.Periodic a q) (s : ℂ) :
    AnalyticAt ℂ (cleared q a) s := by
  by_cases hs : s = 1
  · subst s
    have hb := show 0 < (2 : ℕ) by decide
    have hd : AnalyticAt ℂ (dslope (factor 2) 1) 1 :=
      ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr
        (fun w _ ↦ (analyticAt_factor hb w).differentiableAt.differentiableWithinAt)).analyticAt
          univ_mem
    have hn : dslope (factor 2) 1 1 ≠ 0 := by
      rw [dslope_same, (factor_deriv hb).deriv]
      exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
    refine ((analyticAt_numerator hb hq ha 1).div hd hn).congr ?_
    filter_upwards [hd.continuousAt.eventually_ne hn] with w hw
    rw [Pi.div_apply, cleared]
    split
    · rename_i h
      subst w
      rw [dslope_same, (factor_deriv hb).deriv] at hw ⊢
      rw [numerator_one hb hq ha, mul_div_cancel_right₀ _ hw]
    · rename_i h
      have hz : factor 2 1 = 0 := by simp [factor]
      rw [dslope_of_ne _ h, slope_def_field, hz, sub_zero] at hw ⊢
      rw [quotient_eq hb hq ha (div_ne_zero_iff.mp hw).1]
      rw [div_div_eq_mul_div, mul_div_assoc', mul_comm]
  · have hi : AnalyticAt ℂ (fun z ↦ z - 1) s := analyticAt_id.sub analyticAt_const
    refine (hi.mul (analyticAt_quotient hq ha hs)).congr ?_
    filter_upwards [isOpen_ne.eventually_mem hs] with w hw
    simp [cleared, hw]

/-- Multiplying by `s - 1` recovers the exact residue in the limit. -/
theorem tendsto_residue (hq : 0 < q) (ha : Function.Periodic a q) :
    Tendsto (fun s ↦ (s - 1) * quotient q a s) (𝓝[≠] 1) (𝓝 (mean q a)) := by
  have ht := (analyticAt_cleared hq ha 1).continuousAt.continuousWithinAt
    (s := ({1} : Set ℂ)ᶜ)
  rw [ContinuousWithinAt, show cleared q a 1 = mean q a by simp [cleared]] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact ite_eq_right (show w ≠ 1 from hw)

end

end TDCSG.Continuation.PeriodicSeries

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeriesCharts

/-!
# Binary and ternary charts for arbitrary periodic coefficients

Sifting at any positive base produces a centered coefficient. After analytic
continuation the two quotients for bases two and three cover the plane except one.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

/-- The base-`b` regularization of a periodic coefficient. -/
def sieve (b : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n - if b ∣ n then (b : ℂ) * a (n / b) else 0

/-- Scalar factor for base `b`. -/
def factor (b : ℕ) (s : ℂ) : ℂ := 1 - (b : ℂ) ^ (1 - s)

/-- The regularized numerator for base `b`. -/
def numerator (b q : ℕ) (a : ℕ → ℂ) : ℂ → ℂ := entire (b * q) (sieve b a)

/-- Use the binary quotient unless it has a vanishing denominator. -/
def quotient (q : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  if factor 2 s = 0 then numerator 3 q a s / factor 3 s
  else numerator 2 q a s / factor 2 s

private theorem sum_periods (ha : Function.Periodic a q) (b : ℕ) :
    ∑ n ∈ range (b * q), a n = b * ∑ n ∈ range q, a n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl fun i _ ↦ (congrArg a (add_comm _ _)).trans (ha.nat_mul b i)

private theorem sum_multiples (hb : 0 < b) (q : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ range (b * q), if b ∣ n then (b : ℂ) * a (n / b) else 0) =
      b * ∑ n ∈ range q, a n := by
  rw [← sum_filter, mul_sum]
  symm
  refine sum_bij (fun n _ ↦ b * n) ?_ ?_ ?_ ?_
  · exact fun n hn ↦ mem_filter.mpr
      ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hn) hb), dvd_mul_right b n⟩
  · exact fun _ _ _ _ ↦ Nat.mul_left_cancel hb
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    exact ⟨n / b, mem_range.mpr ((Nat.mul_lt_mul_left hb).mp
      (by rw [Nat.mul_div_cancel' hd]; exact mem_range.mp hn)), Nat.mul_div_cancel' hd⟩
  · intro n _
    rw [Nat.mul_div_cancel_left n hb]

theorem centered_sieve (hb : 0 < b) (hq : 0 < q) (ha : Function.Periodic a q) :
    Centered (b * q) (sieve b a) := by
  refine ⟨Nat.mul_pos hb hq, ?_, ?_⟩
  · intro n
    simp only [sieve, ← Nat.dvd_add_iff_left (dvd_mul_right b q),
      Nat.add_mul_div_left n q hb]
    rw [show a (n + b * q) = a n from ha.nat_mul b n, ha]
  · simp only [sieve, sum_sub_distrib, sum_periods ha, sum_multiples hb, sub_self]

theorem analyticAt_numerator (hb : 0 < b) (hq : 0 < q) (ha : Function.Periodic a q)
    (s : ℂ) : AnalyticAt ℂ (numerator b q a) s :=
  analyticAt_entire (centered_sieve hb hq ha) s

theorem analyticAt_factor (hb : 0 < b) (s : ℂ) : AnalyticAt ℂ (factor b) s :=
  ((differentiable_const (1 : ℂ)).sub (((differentiable_const (1 : ℂ)).sub
    differentiable_id).const_cpow
      (Or.inl (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne')))).analyticAt s

theorem delta_zero_nat (s : ℂ) (n : ℕ) : delta 0 s (n + 1) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  simp [delta]

/-- On the initial half-plane the sifted series is the original times the scalar
factor. Reindex the terms at positive multiples using an injection of natural numbers. -/
theorem numerator_eq (hb : 0 < b) (hq : 0 < q) (ha : Function.Periodic a q) (hs : 1 < s.re) :
    numerator b q a s = factor b s * series 0 a s := by
  have hsum := (summable_series hq ha (k := 0) (s := s) (by simpa)).hasSum
  let f := fun n : ℕ ↦ (if b ∣ n + 1 then (b : ℂ) * a ((n + 1) / b) else 0) *
    delta 0 s (n + 1)
  let j := fun n : ℕ ↦ (b * (n + 1)).pred
  have hj (n : ℕ) : j n + 1 = b * (n + 1) := Nat.succ_pred_eq_of_pos (by positivity)
  have hi : Function.Injective j := by
    intro m n he
    exact Nat.succ.inj (Nat.mul_left_cancel hb (by rw [← hj m, ← hj n, he]))
  have hz (n : ℕ) (hn : n ∉ Set.range j) : f n = 0 := by
    have hnd : ¬b ∣ n + 1 := by
      rintro ⟨_ | m, hm⟩
      · simp at hm
      · exact hn ⟨m, Nat.succ.inj ((hj m).trans hm.symm)⟩
    simp [f, hnd]
  have hf : HasSum f ((b : ℂ) ^ (1 - s) * series 0 a s) := by
    apply (hi.hasSum_iff hz).mp
    apply (hsum.mul_left ((b : ℂ) ^ (1 - s))).congr_fun
    intro n
    simp only [Function.comp_apply, f, delta_zero_nat, hj, ite_eq_left (dvd_mul_right b _),
      Nat.mul_div_cancel_left _ hb, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
      sub_eq_add_neg, Complex.cpow_add 1 (-s) (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne'),
      Complex.cpow_one]
    ring
  rw [numerator, entire_eq_series (centered_sieve hb hq ha) hs, factor, sub_mul, one_mul]
  apply HasSum.tsum_eq
  apply (hsum.sub hf).congr_fun
  intro n
  simp only [sieve, f, sub_mul]

private theorem initial_neighbourhood :
    ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
  (isOpen_lt continuous_const Complex.continuous_re).eventually_mem (by norm_num)

/-- Cross multiplication extends over all zeros of both scalar factors. -/
theorem cross (hb : 0 < b) {c : ℕ} (hc : 0 < c) (hq : 0 < q) (ha : Function.Periodic a q)
    (s : ℂ) : factor b s * numerator c q a s = factor c s * numerator b q a s := by
  have h₁ : AnalyticOnNhd ℂ (factor b * numerator c q a) univ :=
    fun w _ ↦ (analyticAt_factor hb w).mul (analyticAt_numerator hc hq ha w)
  have h₂ : AnalyticOnNhd ℂ (factor c * numerator b q a) univ :=
    fun w _ ↦ (analyticAt_factor hc w).mul (analyticAt_numerator hb hq ha w)
  refine congrFun (h₁.eq_of_eventuallyEq h₂ (z₀ := 2) ?_) s
  filter_upwards [initial_neighbourhood] with w hw
  simp only [Pi.mul_apply, numerator_eq hb hq ha hw, numerator_eq hc hq ha hw]
  ring

private theorem factor_eq_zero_iff (hb : 0 < b) :
    factor b s = 0 ↔ ∃ m : ℤ, (Real.log b : ℂ) * (1 - s) =
      m * (2 * Real.pi * Complex.I) := by
  rw [factor, sub_eq_zero, eq_comm, Complex.cpow_def_of_ne_zero
    (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne'), Complex.exp_eq_one_iff,
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast]

private theorem log_relation (n m : ℤ)
    (h : (n : ℂ) * (Real.log 2 : ℂ) = m * (Real.log 3 : ℂ)) : n = 0 := by
  have he := congrArg norm h
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
    Complex.norm_of_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le,
    Complex.norm_of_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le,
    ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs] at he
  have hp := congrArg Real.exp he
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)] at hp
  have hnat : 2 ^ n.natAbs = (3 : ℕ) ^ m.natAbs := by exact_mod_cast hp
  by_contra hne
  have hd : 2 ∣ (3 : ℕ) ^ m.natAbs :=
    hnat ▸ dvd_pow_self _ (Int.natAbs_ne_zero.mpr hne)
  exact (by decide : ¬2 ∣ (3 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hd)

/-- The exceptional sets for the two choices of base meet only at one. -/
theorem factor_cover (hs : s ≠ 1) : factor 2 s ≠ 0 ∨ factor 3 s ≠ 0 := by
  by_contra! h
  obtain ⟨m, hm⟩ := (factor_eq_zero_iff (by decide : 0 < 2)).mp h.1
  obtain ⟨n, hn⟩ := (factor_eq_zero_iff (by decide : 0 < 3)).mp h.2
  norm_num only [Nat.cast_ofNat] at hm hn
  have hzero : n = 0 := by
    apply log_relation n m
    apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hs))
    rw [mul_assoc, mul_assoc, hm, hn]
    ring
  rw [hzero, Int.cast_zero, zero_mul] at hn
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne') (sub_ne_zero.mpr (Ne.symm hs))) hn

/-- Both regularizations give the very same quotient on their regular loci. -/
theorem quotient_eq (hb : 0 < b) (hq : 0 < q) (ha : Function.Periodic a q)
    (hs : factor b s ≠ 0) :
    quotient q a s = numerator b q a s / factor b s := by
  have he (c : ℕ) (hc : 0 < c) (hn : factor c s ≠ 0) :
      numerator c q a s / factor c s = numerator b q a s / factor b s := by
    rw [div_eq_div_iff hn hs, mul_comm, mul_comm (numerator b q a s), cross hb hc hq ha]
  unfold quotient
  split
  · rename_i h₂
    have h : s ≠ 1 := by
      rintro rfl
      simp [factor] at hs
    exact he 3 (by decide) ((factor_cover h).resolve_left (not_not.mpr h₂))
  · exact he 2 (by decide) (by assumption)

theorem analyticAt_quotient (hq : 0 < q) (ha : Function.Periodic a q) (hs : s ≠ 1) :
    AnalyticAt ℂ (quotient q a) s := by
  have h (c : ℕ) (hc : 0 < c) (hne : factor c s ≠ 0) : AnalyticAt ℂ (quotient q a) s := by
    refine ((analyticAt_numerator hc hq ha s).div (analyticAt_factor hc s) hne).congr ?_
    filter_upwards [(analyticAt_factor hc s).continuousAt.eventually_ne hne] with w hw
    exact (quotient_eq hc hq ha hw).symm
  exact (factor_cover hs).elim (h 2 (by decide)) (h 3 (by decide))

theorem quotient_eq_series (hq : 0 < q) (ha : Function.Periodic a q) (hs : 1 < s.re) :
    quotient q a s = series 0 a s := by
  have h (c : ℕ) (hc : 0 < c) (hne : factor c s ≠ 0) : quotient q a s = series 0 a s := by
    rw [quotient_eq hc hq ha hne, numerator_eq hc hq ha hs, mul_div_cancel_left₀ _ hne]
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  exact (factor_cover hs').elim (h 2 (by decide)) (h 3 (by decide))

end

end TDCSG.Continuation.PeriodicSeries

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeriesBasic

/-!
# Entire continuation of centered periodic Dirichlet series

Summation by parts on the smaller of each pair of half-planes proves agreement
directly. The number of summations used to define the entire function can then be
held fixed near any one argument.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

private theorem majorant {C M p : ℝ} (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) (hp : 1 < p)
    (hs : p ≤ s.re + k) (hr : rising k s ≤ M) (n : ℕ) :
    ‖a n * delta k s (n + 1)‖ ≤ C * M * ((n : ℝ) + 1) ^ (-p) := by
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (ha _) ?_ (norm_nonneg _) hC
  refine (norm_delta_le k s (by positivity) (by linarith)).trans ?_
  exact mul_le_mul hr (Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg hs))
    (by positivity) ((rising_nonneg _ _).trans hr)

private theorem summable_majorant (C M : ℝ) {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ C * M * ((n : ℝ) + 1) ^ (-p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
    (show -p < -1 by linarith))
  simpa using h.mul_left (C * M)

theorem summable_delta (hq : 0 < q) (ha : Function.Periodic a q) (hs : 1 < s.re + k) :
    Summable fun n : ℕ ↦ a n * delta k s (n + 1) := by
  obtain ⟨C, hC, ha⟩ := periodic_bound hq ha
  exact (summable_majorant C (rising k s) hs).of_norm_bounded
    (majorant hC ha hs le_rfl le_rfl)

private theorem shift_periodic (ha : Function.Periodic a q) :
    Function.Periodic (fun n ↦ a (n + 1)) q := by
  intro n
  simpa only [add_right_comm n q 1] using ha (n + 1)

theorem summable_series (hq : 0 < q) (ha : Function.Periodic a q) (hs : 1 < s.re + k) :
    Summable fun n : ℕ ↦ a (n + 1) * delta k s (n + 1) :=
  summable_delta hq (shift_periodic ha) hs

/-- Each point of the indicated half-plane has an open neighbourhood with a common
summable majorant. In particular this applies at order zero for arbitrary periodic data. -/
theorem analyticAt_series (hq : 0 < q) (ha : Function.Periodic a q) (hs : 1 < s.re + k) :
    AnalyticAt ℂ (series k a) s := by
  obtain ⟨p, hp, hp'⟩ := exists_between hs
  obtain ⟨C, hC, hb⟩ := periodic_bound hq (shift_periodic ha)
  let M := rising k s + 1
  let U := {w : ℂ | p < w.re + k} ∩ {w | rising k w < M}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)).inter
      (isOpen_lt (continuous_rising k) continuous_const)
  have hu : s ∈ U := ⟨hp', lt_add_one (rising k s)⟩
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n : ℕ ↦ fun w ↦ a (n + 1) * delta k w (n + 1))
    (summable_majorant C M hp)
    (fun n ↦ (differentiable_const _ |>.mul
      (differentiable_delta k (show 0 < (n : ℝ) + 1 by positivity))).differentiableOn)
    ho (fun n w hw ↦ majorant hC hb hp hw.1.le hw.2.le n)).analyticAt (ho.mem_nhds hu)

theorem analyticAt_chart (ha : Centered q a) (hs : 1 < s.re + k) :
    AnalyticAt ℂ (chart q a k) s := by
  have hd : Differentiable ℂ (boundary q a k) :=
    (Differentiable.fun_sum fun j _ ↦
      (differentiable_const _).mul (differentiable_delta j zero_lt_one)).neg
  exact (hd.analyticAt s).add (analyticAt_series ha.pos (ha.iterate k).periodic hs)

/-- One partial summation on the whole domain of absolute convergence of the
left side. The lower boundary contribution is negative. -/
theorem series_step (ha : Centered q a) (hs : 1 < s.re + k) :
    series k a s =
      series (k + 1) (primitive q a) s - primitive q a 0 * delta k s 1 := by
  let A := fun n : ℕ ↦ primitive q a (n + 1) * delta k s (n + 1)
  let B := fun n : ℕ ↦ primitive q a n * delta k s (n + 1)
  have hA : Summable A := summable_series ha.pos ha.next.periodic hs
  have hB : Summable B := summable_delta ha.pos ha.next.periodic hs
  have h₁ : series k a s = ∑' n, (A n - B n) := by
    apply tsum_congr
    intro n
    simp only [A, B, ← sub_mul, primitive_sub]
  have h₂ : series (k + 1) (primitive q a) s = ∑' n, (A n - B (n + 1)) := by
    apply tsum_congr
    intro n
    simp only [A, B, delta, mul_sub, Nat.cast_add, Nat.cast_one]
  rw [h₁, h₂, hA.tsum_sub hB, hA.tsum_sub ((summable_nat_add_iff 1).mpr hB),
    hB.tsum_eq_zero_add, sub_add_eq_sub_sub, sub_right_comm]
  simp only [B, Nat.cast_zero, zero_add]

theorem chart_step (ha : Centered q a) (hs : 1 < s.re + k) :
    chart q a (k + 1) s = chart q a k s := by
  unfold chart boundary
  rw [sum_range_succ, series_step (ha.iterate k) hs, Function.iterate_succ_apply']
  ring

private theorem chart_add (ha : Centered q a) (hs : 1 < s.re + k) (j : ℕ) :
    chart q a (k + j) s = chart q a k s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, chart_step ha (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) j)]), ih]

/-- Any absolutely convergent chart computes the continued function. -/
theorem entire_eq_chart (ha : Centered q a) (hs : 1 < s.re + k) :
    entire q a s = chart q a k s := by
  have hd : 1 < s.re + ((↑(⌊|s.re|⌋₊ + 2 : ℕ)) : ℝ) := by
    push_cast
    linarith [neg_le_abs s.re, Nat.lt_floor_add_one |s.re|]
  exact (chart_add ha hd k).symm.trans (by rw [add_comm, chart_add ha hs])

theorem entire_eq_series (ha : Centered q a) (hs : 1 < s.re) :
    entire q a s = series 0 a s := by
  rw [entire_eq_chart ha (k := 0) (by simpa)]
  simp [chart, boundary]

/-- Every centered periodic Dirichlet series continues to the entire plane. -/
theorem analyticAt_entire (ha : Centered q a) (s : ℂ) : AnalyticAt ℂ (entire q a) s := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 - s.re)
  have hs : 1 < s.re + k := by linarith
  refine (analyticAt_chart ha hs).congr ?_
  filter_upwards [(isOpen_lt continuous_const
    (Complex.continuous_re.add (continuous_const (y := (k : ℝ))))).eventually_mem hs] with w hw
  exact (entire_eq_chart ha hw).symm

end

end TDCSG.Continuation.PeriodicSeries

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeriesCharts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Explicit truncation error on the continuation charts

Each centered primitive increases a coefficient bound by at most twice the
period. A scalar mean value estimate makes the tail majorant telescope.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

/-- Finite approximation including the full boundary contribution. -/
def truncate (q : ℕ) (a : ℕ → ℂ) (k N : ℕ) (s : ℂ) : ℂ :=
  boundary q a k s +
    ∑ n ∈ range N, ((primitive q)^[k] a) (n + 1) * delta k s (n + 1)

theorem norm_primitive_le (ha : Centered q a) {C : ℝ} (hC : ∀ n, ‖a n‖ ≤ C) (n : ℕ) :
    ‖primitive q a n‖ ≤ 2 * q * C := by
  have hc := (norm_nonneg _).trans (hC 0)
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr ha.pos
  have h (i : ℕ) (hi : i < q) : ‖accum a i‖ ≤ q * C := by
    refine (norm_sum_le_of_le (range i) (n := fun _ ↦ C) (fun j _ ↦ hC (j + 1))).trans ?_
    simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le : (i : ℝ) ≤ q) hc
  rw [← ha.next.periodic.map_mod_nat n, primitive]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_natCast, two_mul, add_mul]
  refine add_le_add (h _ (Nat.mod_lt n ha.pos)) ((div_le_iff₀' hp).mpr ?_)
  simpa using norm_sum_le_of_le (range q) (f := accum a) (n := fun _ ↦ (q : ℝ) * C)
    (fun i hi ↦ h i (mem_range.mp hi))

theorem norm_iterate_le (ha : Centered q a) {C : ℝ} (hC : ∀ n, ‖a n‖ ≤ C) (k n : ℕ) :
    ‖((primitive q)^[k] a) n‖ ≤ (2 * q : ℝ) ^ k * C := by
  induction k generalizing n with
  | zero => simpa using hC n
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact norm_primitive_le (ha.iterate k) ih n

private theorem rpow_step {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    (x + 1) ^ (-p) ≤ x ^ (1 - p) / (p - 1) - (x + 1) ^ (1 - p) / (p - 1) := by
  let f := fun t : ℝ ↦ t ^ (1 - p)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f ((1 - p) * t ^ (-p)) t := by
    simpa only [sub_right_comm (1 : ℝ) p 1, sub_self, zero_sub] using
      Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl ht.ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ (1 - p) * t ^ (-p))
    (lt_add_one x) (fun t ht ↦ (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (hx.trans ht.1))
  rw [← sub_div, le_div_iff₀' (by linarith : 0 < p - 1)]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le (by linarith : -p ≤ 0))
    (sub_nonneg.mpr hp.le)).trans ?_
  simp only [f, add_sub_cancel_left, div_one] at he
  linarith

private theorem norm_tail {p D : ℝ} {f : ℕ → ℂ} (hf : Summable f) (hp : 1 < p) (hD : 0 ≤ D)
    (h : ∀ n : ℕ, ‖f n‖ ≤ D * (n + 1 : ℝ) ^ (-p)) {N : ℕ} (hN : 0 < N) :
    ‖∑' n, f n - ∑ n ∈ range N, f n‖ ≤ D * N ^ (1 - p) / (p - 1) := by
  rw [← hf.sum_add_tsum_nat_add N, add_sub_cancel_left, mul_div_assoc]
  apply le_of_tendsto (((summable_nat_add_iff N).mpr hf).hasSum.tendsto_sum_nat.norm)
  let F := fun n : ℕ ↦ (n + N : ℝ) ^ (1 - p) / (p - 1)
  filter_upwards with M
  calc
    _ ≤ ∑ i ∈ range M, D * (F i - F (i + 1)) := by
      refine norm_sum_le_of_le _ fun i _ ↦ (h _).trans (mul_le_mul_of_nonneg_left ?_ hD)
      simp only [F, Nat.cast_add, Nat.cast_one, add_right_comm (i : ℝ) 1 (N : ℝ)]
      exact rpow_step hp (by positivity)
    _ = D * (F 0 - F M) := by rw [← mul_sum, sum_range_sub']
    _ ≤ _ := by
      have hx : 0 ≤ F M := div_nonneg (by positivity) (sub_nonneg.mpr hp.le)
      simpa only [F, Nat.cast_zero, zero_add] using
        mul_le_mul_of_nonneg_left (sub_le_self (F 0) hx) hD

/-- A finite certified approximation on every continuation half-plane. -/
theorem norm_entire_sub_truncate_le (ha : Centered q a) {C : ℝ} (hC : ∀ n, ‖a n‖ ≤ C)
    {N : ℕ} (hN : 0 < N) (hs : 1 < s.re + k) :
    ‖entire q a s - truncate q a k N s‖ ≤
      (2 * q : ℝ) ^ k * C * rising k s * N ^ (1 - (s.re + k)) / (s.re + k - 1) := by
  have hc := (norm_nonneg _).trans (hC 0)
  have hr := rising_nonneg k s
  rw [entire_eq_chart ha hs, chart, truncate, add_sub_add_left_eq_sub]
  refine norm_tail (summable_series ha.pos (ha.iterate k).periodic hs) hs (by positivity) ?_ hN
  intro n
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_iterate_le ha hC k (n + 1))
    (norm_delta_le k s (by positivity) (by linarith)) (norm_nonneg _) (by positivity)

end

end TDCSG.Continuation.PeriodicSeries

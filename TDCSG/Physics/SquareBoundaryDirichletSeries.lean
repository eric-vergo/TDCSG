/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryDirichletBound
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Continuation of the Dirichlet series of optimal dimensions
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology

namespace Dirichlet

def base (s : ℂ) := Complex.exp (-s * Real.log 6)
def scale (s : ℂ) := Complex.exp (s * Real.log 61440)
def arg (s : ℂ) := (b : ℂ) * base s

def tail (s : ℂ) := ∑' k : ℕ, error k s * base s ^ k

def line : ℝ := Real.log b / Real.log 6

theorem six_log_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
theorem line_neg : line < 0 := div_neg_of_neg_of_pos (Real.log_neg b_pos b_lt) six_log_pos

theorem norm_base (s : ℂ) : ‖base s‖ = Real.exp (-(s.re * Real.log 6)) := by
  simp only [base, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_mul]

theorem norm_arg (s : ℂ) : ‖arg s‖ = b * ‖base s‖ := by
  rw [arg, norm_mul, Complex.norm_real, Real.norm_of_nonneg b_pos.le]

theorem arg_lt (s : ℂ) : ‖arg s‖ < 1 ↔ line < s.re := by
  rw [norm_arg, norm_base, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _),
    line, div_lt_iff₀ six_log_pos, Real.log_lt_iff_lt_exp b_pos]

theorem arg_eq (s : ℂ) : ‖arg s‖ = 1 ↔ s.re = line := by
  rw [norm_arg, norm_base, Real.exp_neg, ← div_eq_mul_inv,
    div_eq_one_iff_eq (Real.exp_pos _).ne', line, eq_div_iff six_log_pos.ne']
  exact ⟨fun h ↦ by rw [h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log b_pos]⟩

theorem tail_series {s : ℂ} (hs : ‖arg s‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ error k s * base s ^ k) (tail s) ∧ AnalyticAt ℂ tail s := by
  have hq : 2 / 3 * ‖base s‖ < 1 := by
    rw [norm_arg] at hs
    exact (mul_lt_mul_of_pos_right q_lt (norm_pos_iff.mpr (Complex.exp_ne_zero _))).trans_le hs
  obtain ⟨r, hr, hr'⟩ := exists_between hq
  let M := ‖s‖ + 1
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨C, hC, hu⟩ := uniform M hM
  let U := {z : ℂ | ‖z‖ < M} ∩ {z : ℂ | 2 / 3 * ‖base z‖ < r}
  have ho : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (by unfold base; fun_prop) continuous_const)
  have hm : s ∈ U := ⟨lt_add_one ‖s‖, hr⟩
  let F (k : ℕ) (z : ℂ) := error k z * base z ^ k
  have hd (k : ℕ) : Differentiable ℂ (F k) :=
    (differentiable_error k).mul ((show Differentiable ℂ base by unfold base; fun_prop).pow _)
  choose B hB using fun k ↦ (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    (hd k).continuous.continuousOn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let bound (k : ℕ) := if N ≤ k then C * r ^ k else B k
  have hb : Summable bound := by
    apply Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one (le_trans (by positivity) hr.le) hr').mul_left C)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with k hk
    have hr₀ : 0 ≤ r := le_trans (by positivity) hr.le
    simp only [bound, ite_eq_left hk, Real.norm_of_nonneg (mul_nonneg hC (pow_nonneg hr₀ k)),
      le_refl]
  have hbound (k : ℕ) (z : ℂ) (hz : z ∈ U) : ‖F k z‖ ≤ bound k := by
    unfold bound
    split
    · rename_i hk
      unfold F
      rw [norm_mul, norm_pow]
      apply (mul_le_mul_of_nonneg_right (hN _ hk _ hz.1.le) (pow_nonneg (norm_nonneg _) _)).trans
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz.2.le k) hC
    · exact hB k _ (by simpa using hz.1.le)
  exact ⟨(hb.of_norm_bounded (fun k ↦ hbound k _ hm)).hasSum,
    (Complex.differentiableOn_tsum_of_summable_norm hb (fun k ↦ (hd k).differentiableOn)
      ho hbound).analyticAt (ho.mem_nhds hm)⟩

/-- The geometric term and angular correction have different singular sets. -/
def continuation (s : ℂ) :=
  scale s * ((1 - base s)⁻¹ - 2 * s * series signal (arg s) + tail s)

theorem meromorphic {s : ℂ} (hs : line < s.re) : MeromorphicAt continuation s := by
  have ha := (arg_lt _).mpr hs
  have hm := ((signal_series ha).2.comp (f := arg) (by unfold arg base; fun_prop)).meromorphicAt
  have ht := (tail_series ha.le).2.meromorphicAt
  unfold continuation scale
  apply MeromorphicAt.fun_mul (by fun_prop)
  apply MeromorphicAt.fun_add _ ht
  apply MeromorphicAt.fun_sub (by unfold base; fun_prop)
  exact MeromorphicAt.fun_mul (by fun_prop) hm

private theorem term {k : ℕ} (hk : 9 ≤ k) (s : ℂ) :
    (capacity projective k : ℂ) ^ (-s) = scale s * (weight k s * base s ^ k) := by
  have h : 1 ≤ capacity projective k :=
    (achievable_iff_le _ _ _).mp ((projective_identification k).mpr hk)
  have hp : (capacity projective k : ℝ) ≠ 0 := by positivity
  have hc : (capacity projective k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl : Complex.log (capacity projective k) =
      (Real.log (capacity projective k) : ℂ) := by
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero hc, hl, scale, weight, ite_eq_left hk, base,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
    ratio, Real.log_div (mul_ne_zero (by norm_num) hp) (by positivity),
    Real.log_mul (by norm_num) hp, Real.log_pow]
  push_cast
  congr 1
  ring

/-- Original series, indexed from the first nonzero capacity. -/
theorem hasSum {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ ↦ (capacity projective (k + 9) : ℂ) ^ (-s)) (continuation s) := by
  have hb : ‖base s‖ < 1 := by
    rw [norm_base, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos hs six_log_pos)
  have ha := (arg_lt _).mpr (line_neg.trans hs)
  have hw : HasSum (fun k : ℕ ↦ scale s * (weight k s * base s ^ k)) (continuation s) := by
    refine ((((hasSum_geometric_of_norm_lt_one hb).sub
      ((signal_series ha).1.mul_left (2 * s))).add
      (tail_series ha.le).1).mul_left (scale s)).congr_fun fun k ↦ ?_
    simp only [arg, error, linear, mul_pow]
    push_cast
    ring
  have hz : ∑ k ∈ range 9, scale s * (weight k s * base s ^ k) = 0 := by
    exact sum_eq_zero fun k hk ↦ by simp [weight, not_le.mpr (mem_range.mp hk)]
  have hu := (hasSum_nat_add_iff' 9).mpr hw
  rw [hz, sub_zero] at hu
  exact hu.congr_fun fun k ↦ term (by omega) s

end Dirichlet

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryCapacity
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Meromorphic continuation to the first correction circle
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology

/-- Ordinary generating function of a real sequence. -/
def series (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k, (a k : ℂ) * z ^ k

theorem power_series {a : ℕ → ℝ} {C R : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R)
    (ha : ∀ k, |a k| ≤ C * R ^ k) {z : ℂ} (hz : R * ‖z‖ < 1) :
    HasSum (fun k ↦ (a k : ℂ) * z ^ k) (series a z) ∧ AnalyticAt ℂ (series a) z := by
  obtain ⟨r, hzr, hr'⟩ := exists_between hz
  have hu := (summable_geometric_of_lt_one (lt_of_le_of_lt (by positivity) hzr).le hr').mul_left C
  have hb (k : ℕ) (w : ℂ) (hw : R * ‖w‖ < r) : ‖(a k : ℂ) * w ^ k‖ ≤ C * r ^ k := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (norm_nonneg _) _)).trans
    rw [mul_assoc, ← mul_pow]
    gcongr
  have ho : IsOpen {w : ℂ | R * ‖w‖ < r} :=
    isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  exact ⟨(hu.of_norm_bounded (fun k ↦ hb k z hzr)).hasSum,
    (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun k : ℕ ↦ fun w ↦ (a k : ℂ) * w ^ k) hu
      (fun k ↦ ((differentiable_const _).mul (differentiable_id.pow _)).differentiableOn)
      ho hb).analyticAt (ho.mem_nhds hzr)⟩

/-- Coefficients left after subtracting the geometric and angular terms. -/
def residual (k : ℕ) : ℝ :=
  capacity projective k - 6 ^ k / 61440 - rho ^ k * signal k / 30720

theorem residual_series {z : ℂ} (hz : 4 * ‖z‖ < 1) :
    HasSum (fun k ↦ (residual k : ℂ) * z ^ k) (series residual z) ∧
      AnalyticAt ℂ (series residual) z :=
  power_series (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4) expansion hz

theorem signal_series {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k ↦ (signal k : ℂ) * w ^ k) (series signal w) ∧
      AnalyticAt ℂ (series signal) w :=
  power_series (by norm_num : (0 : ℝ) ≤ 15) (by norm_num : (0 : ℝ) ≤ 1)
    (by simpa using signal_bound) (by simpa using hw)

def pole (z : ℂ) : ℂ := (1 - 6 * z)⁻¹ / 61440

/-- Explicit continuation of the dimension series. -/
def chart (z : ℂ) : ℂ :=
  pole z + series signal (rho * z) / 30720 + series residual z

theorem norm_scale (z : ℂ) : ‖(rho : ℂ) * z‖ = rho * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg rho_pos.le]

theorem residual_domain {z : ℂ} (hz : rho * ‖z‖ ≤ 1) : 4 * ‖z‖ < 1 := by
  by_cases h : z = 0
  · simp [h]
  exact (mul_lt_mul_of_pos_right four_lt_rho (norm_pos_iff.mpr h)).trans_le hz

theorem continued {z : ℂ} (hz : rho * ‖z‖ < 1) :
    HasSum (fun k ↦ ((capacity projective k : ℂ) - 6 ^ k / 61440) * z ^ k)
      (series signal (rho * z) / 30720 + series residual z) ∧
      AnalyticAt ℂ (fun w ↦ series signal (rho * w) / 30720 + series residual w) z := by
  obtain ⟨hs, ha⟩ := signal_series ((norm_scale z).trans_lt hz)
  obtain ⟨ht, hb⟩ := residual_series (residual_domain hz.le)
  refine ⟨((hs.div_const 30720).add ht).congr_fun (fun k ↦ ?_), ?_⟩
  · simp only [residual, mul_pow]
    push_cast
    ring
  · exact ((ha.comp (f := fun w ↦ (rho : ℂ) * w) (by fun_prop)).div_const).add hb

theorem original {z : ℂ} (hz : 6 * ‖z‖ < 1) :
    HasSum (fun k ↦ (capacity projective k : ℂ) * z ^ k) (chart z) := by
  have hg := hasSum_geometric_of_norm_lt_one (ξ := 6 * z) (by
    rw [norm_mul]; norm_num; exact hz)
  have hw := (mul_le_mul_of_nonneg_right rho_lt_six.le (norm_nonneg z)).trans_lt hz
  rw [chart, add_assoc]
  refine ((hg.div_const 61440).add (continued hw).1).congr_fun fun k ↦ ?_
  rw [mul_pow]
  ring

theorem pole_meromorphic (z : ℂ) : MeromorphicAt pole z := by
  unfold pole
  fun_prop

theorem chart_meromorphic {z : ℂ} (hz : rho * ‖z‖ < 1) : MeromorphicAt chart z := by
  unfold chart
  simp_rw [add_assoc]
  exact (pole_meromorphic _).add (continued hz).2.meromorphicAt

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

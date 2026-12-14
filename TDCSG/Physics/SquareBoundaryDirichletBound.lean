/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryObstruction
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Dirichlet estimates for the projective dimensions
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology

namespace Dirichlet

/-- The relative size of the angular correction. -/
def b : ℝ := rho / 6

theorem b_pos : 0 < b := div_pos rho_pos (by norm_num)
theorem b_lt : b < 1 := by unfold b; linarith [rho_lt_six]
theorem q_lt : 2 / 3 < b := by unfold b; linarith [four_lt_rho]
theorem b_sq : b ^ 2 ≤ 2 / 3 := by unfold b; nlinarith [rho_sq]

/-- Ratio to the leading exponential scale. -/
def ratio (k : ℕ) : ℝ := 61440 * capacity projective k / 6 ^ k
def linear (k : ℕ) : ℝ := 2 * b ^ k * signal k

theorem ratio_pos {k : ℕ} (hk : 9 ≤ k) : 0 < ratio k := by
  have hc : 1 ≤ capacity projective k :=
    (achievable_iff_le _ _ _).mp ((projective_identification k).mpr hk)
  unfold ratio
  positivity

theorem ratio_error (k : ℕ) :
    |ratio k - 1 - linear k| ≤ 122880 * (2 / 3 : ℝ) ^ k := by
  have he : ratio k - 1 - linear k = 61440 * residual k / 6 ^ k := by
    rw [ratio, linear, b, residual, div_pow]
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 61440),
    abs_of_pos (by positivity : (0 : ℝ) < 6 ^ k)]
  calc
    _ ≤ 61440 * (2 * 4 ^ k) / (6 : ℝ) ^ k := by gcongr; exact expansion k
    _ = _ := by rw [show (2 / 3 : ℝ) = 4 / 6 by norm_num, div_pow]; ring

theorem ratio_bound (k : ℕ) : |ratio k - 1| ≤ 122910 * b ^ k := by
  have hs : |linear k| ≤ 30 * b ^ k := by
    rw [linear, abs_mul, abs_of_pos (mul_pos (by norm_num) (pow_pos b_pos k))]
    nlinarith only [mul_le_mul_of_nonneg_left (signal_bound k) (pow_pos b_pos k).le]
  have ht := pow_le_pow_left₀ (by norm_num) q_lt.le k
  have hu := abs_add_le (ratio k - 1 - linear k) (linear k)
  rw [sub_add_cancel] at hu
  linarith only [hu, hs, ratio_error k, ht]

/-- Relative inverse power, extended by zero before the first nonzero capacity. -/
def weight (k : ℕ) (s : ℂ) : ℂ :=
  if 9 ≤ k then Complex.exp (-s * Real.log (ratio k)) else 0

def error (k : ℕ) (s : ℂ) := weight k s - 1 + s * linear k

theorem differentiable_error (k : ℕ) : Differentiable ℂ (error k) := by
  unfold error weight
  split <;> fun_prop

private theorem taylor {M : ℝ} (hM : 0 ≤ M) {s z u : ℂ}
    (hs : ‖s‖ ≤ M) (hz : ‖z‖ ≤ 1 / 2) (hm : M * (3 / 2 * ‖z‖) ≤ 1) :
    ‖Complex.exp (-s * Complex.log (1 + z)) - 1 + s * u‖ ≤
      ((M * (3 / 2)) ^ 2 + M) * ‖z‖ ^ 2 + M * ‖z - u‖ := by
  let w := -s * Complex.log (1 + z)
  have hw : ‖w‖ ≤ M * (3 / 2 * ‖z‖) := by
    rw [show w = -s * _ from rfl, norm_mul, norm_neg]
    exact mul_le_mul hs (Complex.norm_log_one_add_half_le_self hz) (norm_nonneg _) hM
  have hl : ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
    apply (Complex.norm_log_one_add_sub_self_le (show ‖z‖ < 1 by linarith)).trans
    have hh : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖z‖)]
  have hc : ‖Complex.exp w - 1 - w‖ ≤ (M * (3 / 2)) ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow, mul_assoc]
    exact (Complex.norm_exp_sub_one_sub_id_le (hw.trans hm)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw _)
  have he : Complex.exp w - 1 + s * u =
      (Complex.exp w - 1 - w) - s * ((Complex.log (1 + z) - z) + (z - u)) := by
    unfold w
    ring
  change ‖Complex.exp w - 1 + s * u‖ ≤ _
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, add_mul, add_assoc, ← mul_add]
  exact add_le_add hc (mul_le_mul hs ((norm_add_le _ _).trans (add_le_add_left hl _))
    (norm_nonneg _) hM)

/-- Uniform on every bounded set of exponents, including complex exponents. -/
theorem uniform (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ s : ℂ, ‖s‖ ≤ M →
      ‖error k s‖ ≤ C * (2 / 3 : ℝ) ^ k := by
  let A := (M * (3 / 2)) ^ 2 + M
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * 122910 ^ 2 + M * 122880, by positivity, ?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one b_pos.le b_lt
  have ht' : Tendsto (fun k ↦ 122910 * b ^ k) atTop (𝓝 0) := by
    simpa using ht.const_mul (122910 : ℝ)
  have hm : Tendsto (fun k ↦ M * (3 / 2 * (122910 * b ^ k))) atTop (𝓝 0) := by
    simpa using (ht'.const_mul (3 / 2 : ℝ)).const_mul M
  filter_upwards [eventually_ge_atTop 9,
    ht'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hm.eventually (gt_mem_nhds zero_lt_one)] with k hk h₁ h₂
  intro s hs
  let z : ℂ := (ratio k : ℂ) - 1
  have hz : ‖z‖ ≤ 122910 * b ^ k := by
    rw [show z = ↑(ratio k - 1) by simp [z], Complex.norm_real, Real.norm_eq_abs]
    exact ratio_bound _
  have he : ‖z - linear k‖ ≤ 122880 * (2 / 3 : ℝ) ^ k := by
    rw [show z - linear k = ↑(ratio k - 1 - linear k) by simp [z], Complex.norm_real,
      Real.norm_eq_abs]
    exact ratio_error _
  have hw : weight k s = Complex.exp (-s * Complex.log (1 + z)) := by
    rw [weight, ite_eq_left hk, Complex.ofReal_log (ratio_pos hk).le, show 1 + z = ratio k by
      unfold z; ring]
  rw [error, hw]
  apply (taylor (u := linear k) hM hs (hz.trans h₁.le)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by norm_num)) hM).trans h₂.le)).trans
  have hh : ‖z‖ ^ 2 ≤ 122910 ^ 2 * (2 / 3 : ℝ) ^ k := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans
    rw [mul_pow, pow_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) b_sq k) (by positivity)
  rw [add_mul (A * _), mul_assoc A, mul_assoc M 122880]
  exact add_le_add (mul_le_mul_of_nonneg_left hh hA) (mul_le_mul_of_nonneg_left he hM)

end Dirichlet

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

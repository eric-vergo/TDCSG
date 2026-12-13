/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PlaneWave
public import TDCSG.CriticalRadius.Five.Labels
import TDCSG.CriticalRadius.Five.Levels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Almost invariant modes at Fibonacci frequencies

Let `F n` sum the five waves in the fifth-root directions at frequency
`2 * Nat.fib n`. The frequency tends to infinity. At every radius and every
point of the plane, each of the two generators changes `F n` by at most
`20 * π * |ψ| ^ n`, where `ψ = 1 - φ` has absolute value less than one.

A turn about zero preserves the sum exactly. Translation by either disk
centre costs at most half the stated bound, by the Fibonacci recurrence.
-/

@[expose] public section

open Complex Filter Topology
open scoped goldenRatio Real

namespace TDCSG.Five

/-- Twice the Fibonacci number clears the denominator in the real parts
of all five directions. -/
noncomputable def goldenFrequency (n : ℕ) : ℝ := 2 * Nat.fib n

/-- Five waves at a common Fibonacci frequency. -/
noncomputable def goldenMode (n : ℕ) : ℂ → ℂ := waveSum dir (goldenFrequency n)

@[fun_prop]
theorem continuous_goldenMode (n : ℕ) : Continuous (goldenMode n) :=
  continuous_waveSum _ _

theorem tendsto_goldenFrequency : Tendsto goldenFrequency atTop atTop := by
  have hf : Tendsto Nat.fib atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 5] with n hm hn
    exact hm.trans (Nat.le_fib_self hn)
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hf).const_mul_atTop (by norm_num : 0 < (2 : ℝ))

/-- Every phase at the right disk centre lies within `|ψ| ^ n` of an integer,
in units of a full turn. -/
theorem goldenFrequency_near_int (n : ℕ) (j : Fin 5) :
    ∃ m : ℤ, |goldenFrequency n * (dir j).re - m| ≤ |ψ| ^ n := by
  rw [goldenFrequency, ← abs_pow]
  by_cases hj : j = 0
  · refine ⟨2 * (Nat.fib n : ℤ), ?_⟩
    simp [hj]
  rcases re_dir_of_ne_zero hj with hj | hj
  · refine ⟨(Nat.fib (n + 1) : ℤ) - Nat.fib n, ?_⟩
    rw [hj, ← Real.fib_succ_sub_goldenRatio_mul_fib, ← abs_neg (a := _ - φ * _)]
    push_cast
    exact le_of_eq (congrArg abs (by ring))
  · refine ⟨-(Nat.fib (n + 1) : ℤ), ?_⟩
    rw [hj, ← Real.fib_succ_sub_goldenRatio_mul_fib]
    push_cast
    exact le_of_eq (congrArg abs (by ring))

private theorem norm_exp_phase_sub_one_le (x : ℝ) (m : ℤ) :
    ‖Complex.exp (2 * π * I * (x : ℂ)) - 1‖ ≤ 2 * π * |x - m| := by
  have he : 2 * π * I * (x : ℂ) = I * ((2 * π * (x - m) : ℝ) : ℂ) + m * (2 * π * I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)])

private theorem norm_goldenMode_add_one_sub_le (n : ℕ) (z : ℂ) :
    ‖goldenMode n (z + 1) - goldenMode n z‖ ≤ 10 * π * |ψ| ^ n := by
  unfold goldenMode waveSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 5, 2 * π * |ψ| ^ n := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [planeWave_add, ← mul_sub_one, norm_mul, norm_planeWave, one_mul]
      obtain ⟨m, hm⟩ := goldenFrequency_near_int n j
      rw [planeWave, mul_one, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact (norm_exp_phase_sub_one_le _ m).trans (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = _ := by simp; ring

private theorem norm_goldenMode_add_center_sub_le (n : ℕ) (z : ℂ) {c : ℂ}
    (hc : c = -1 ∨ c = 1) :
    ‖goldenMode n (z + c) - goldenMode n z‖ ≤ 10 * π * |ψ| ^ n := by
  rcases hc with rfl | rfl
  · rw [norm_sub_rev]
    simpa using norm_goldenMode_add_one_sub_le n (z + -1)
  · exact norm_goldenMode_add_one_sub_le n z

/-- A fifth turn about the origin permutes the five waves. -/
theorem goldenMode_mul_zeta_pow_four (n : ℕ) (z : ℂ) :
    goldenMode n (zeta ^ 4 * z) = goldenMode n z := by
  unfold goldenMode waveSum
  refine Fintype.sum_equiv (Equiv.addRight (4 : Fin 5)) _ _ fun j ↦ ?_
  simp only [Equiv.coe_addRight, dir_add, show dir 4 = zeta ^ 4 from rfl, planeWave, mul_assoc]

private theorem norm_goldenMode_diskRotation_sub_le (n : ℕ) (r : ℝ) (z : ℂ) {c : ℂ}
    (hc : c = -1 ∨ c = 1) :
    ‖goldenMode n (diskRotation 5 c r z) - goldenMode n z‖ ≤ 20 * π * |ψ| ^ n := by
  unfold diskRotation
  split
  · rw [rotation, Nat.cast_ofNat, exp_rotationAngle_five, add_comm c]
    rw [← dist_eq_norm_sub]
    refine (dist_triangle _ (goldenMode n (zeta ^ 4 * (z - c))) _).trans ?_
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    have hb := norm_goldenMode_add_center_sub_le n (zeta ^ 4 * (z - c)) hc
    have ha := norm_goldenMode_add_center_sub_le n (z - c) hc
    rw [sub_add_cancel, norm_sub_rev, ← goldenMode_mul_zeta_pow_four n (z - c)] at ha
    linarith
  · rw [sub_self, norm_zero]
    positivity

/-- Both generators have exponentially small defects, uniformly in point and radius. -/
theorem goldenMode_defect_le (n : ℕ) (r : ℝ) (z : ℂ) :
    ‖goldenMode n (genA 5 r z) - goldenMode n z‖ ≤ 20 * π * |ψ| ^ n ∧
    ‖goldenMode n (genB 5 r z) - goldenMode n z‖ ≤ 20 * π * |ψ| ^ n :=
  ⟨norm_goldenMode_diskRotation_sub_le n r z (.inl rfl),
    norm_goldenMode_diskRotation_sub_le n r z (.inr rfl)⟩

/-- The common uniform bound for the two defects tends to zero. -/
theorem tendsto_goldenMode_bound : Tendsto (fun n : ℕ ↦ 20 * π * |ψ| ^ n) atTop (𝓝 0) := by
  have h : |ψ| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg ψ) h).const_mul (20 * π)

/-- Both defects tend uniformly to zero on the whole plane, even with varying radius. -/
theorem tendstoUniformly_goldenMode_defect :
    TendstoUniformly (fun n (p : ℝ × ℂ) ↦
      goldenMode n (genA 5 p.1 p.2) - goldenMode n p.2) (fun _ ↦ 0) atTop ∧
    TendstoUniformly (fun n (p : ℝ × ℂ) ↦
      goldenMode n (genB 5 p.1 p.2) - goldenMode n p.2) (fun _ ↦ 0) atTop := by
  constructor <;> refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  · filter_upwards [tendsto_goldenMode_bound.eventually (gt_mem_nhds hε)] with n hn p
    rw [dist_zero_left]
    exact (goldenMode_defect_le n p.1 p.2).1.trans_lt hn
  · filter_upwards [tendsto_goldenMode_bound.eventually (gt_mem_nhds hε)] with n hn p
    rw [dist_zero_left]
    exact (goldenMode_defect_le n p.1 p.2).2.trans_lt hn

end TDCSG.Five

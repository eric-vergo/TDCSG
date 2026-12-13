/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.EqualGap
import TDCSG.Supercritical.QuadraticOverlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Limiting constants for equal orders

The two-sided estimate for the first radius and the polygon obstruction give different
leading terms after subtracting the tangency radius and multiplying by the order squared.
-/

public section

open Filter
open scoped Real Topology

namespace TDCSG.Supercritical

private theorem half_angle_tendsto :
    Tendsto (fun n : ℕ ↦ π / n) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop π

private theorem sin_half_angle_tendsto :
    Tendsto (fun n : ℕ ↦ Real.sin (π / n)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp half_angle_tendsto

private theorem scaled_sin_tendsto :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.sin (π / n) ^ 2) atTop (𝓝 (π ^ 2)) := by
  have hne : Tendsto (fun n : ℕ ↦ π / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨half_angle_tendsto, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (show 0 < π / (n : ℝ) by positivity).ne'
  have h := (Real.tendsto_sin_div_nhdsNE_zero.comp hne).const_mul π
  rw [mul_one] at h
  apply (h.pow 2).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (π * (Real.sin (π / n) / (π / n))) ^ 2 = _
  field_simp

private theorem scaled_sqrt_limit {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 1))
    (hs : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (f n - 1)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (√(f n) - 1)) atTop (𝓝 (c / 2)) := by
  have hd : Tendsto (fun n ↦ √(f n) + 1) atTop (𝓝 2) := by
    simpa [one_add_one_eq_two] using hf.sqrt.add_const 1
  apply (hs.div hd two_ne_zero).congr'
  filter_upwards [hf.eventually (lt_mem_nhds zero_lt_one)] with n hn
  change (n : ℝ) ^ 2 * (f n - 1) / (√(f n) + 1) = _
  rw [div_eq_iff (by positivity : √(f n) + 1 ≠ 0), mul_assoc,
    show (√(f n) - 1) * (√(f n) + 1) = f n - 1 by nlinarith [Real.sq_sqrt hn.le]]

private theorem scaled_branch_limit :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (√(1 + 8 * Real.sin (π / n) ^ 2) - 1))
      atTop (𝓝 (4 * π ^ 2)) := by
  rw [show 4 * π ^ 2 = 8 * π ^ 2 / 2 by ring]
  refine scaled_sqrt_limit ?_ ?_
  · simpa using ((sin_half_angle_tendsto.pow 2).const_mul 8).const_add 1
  · apply (scaled_sin_tendsto.const_mul 8).congr'
    exact Eventually.of_forall fun n ↦ by dsimp; ring

/-- The first threshold has leading correction `4π²/n²`. -/
theorem tendsto_scaled_firstRadius_equal :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (firstRadius n n - 1)) atTop (𝓝 (4 * π ^ 2)) := by
  have he : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4352 * Real.sin (π / n) ^ 4))
      atTop (𝓝 0) := by
    have h := (scaled_sin_tendsto.mul (sin_half_angle_tendsto.pow 2)).const_mul 4352
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun n ↦ by dsimp; ring
  have hu := scaled_branch_limit.add he
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    scaled_branch_limit hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 25] with n hn
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (firstRadius_equal_bounds hn).1 _)
      (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 25] with n hn
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [(firstRadius_equal_bounds hn).2]) (sq_nonneg _)

/-- The polygon obstruction has leading correction `17π²/(2n²)`. -/
theorem tendsto_scaled_necklaceRadius :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (necklaceRadius n - 1)) atTop (𝓝 (17 * π ^ 2 / 2)) := by
  have hc : Tendsto (fun n : ℕ ↦ Real.cos (π / n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp half_angle_tendsto
  unfold necklaceRadius
  refine scaled_sqrt_limit ?_ ?_
  · simpa using ((hc.inv₀ one_ne_zero).pow 2).add
      ((sin_half_angle_tendsto.pow 2).const_mul 16)
  have h := scaled_sin_tendsto.mul (((hc.inv₀ one_ne_zero).pow 2).add_const 16)
  rw [show π ^ 2 * ((1 : ℝ)⁻¹ ^ 2 + 16) = 17 * π ^ 2 by ring] at h
  apply h.congr'
  filter_upwards [hc.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hn' : Real.cos (π / n) ≠ 0 := hn.ne'
  field_simp
  linear_combination (n : ℝ) ^ 2 * Real.sin_sq_add_cos_sq (π / n)

private theorem ratio_bounded :
    ∀ᶠ n : ℕ in atTop, (overlapSuperRadius n n - 1) / (firstRadius n n - 1) ≤ 10000 := by
  filter_upwards [eventually_ge_atTop 110] with n hn
  have hu := overlapSuperRadius_le_quadratic hn hn
  have hl := quadratic_lt_firstRadius (m := n) (n := n) (by omega) (by omega)
  rw [min_self] at hu hl
  have hp := one_lt_firstRadius (m := n) (n := n) (admissible_of_seven_le (by omega) (by omega))
  rw [div_le_iff₀ (sub_pos.mpr hp)]
  simp only [div_eq_mul_inv] at hu hl
  linarith

/-- Relative to tangency, the overlap threshold is asymptotically at least `17/8`
times as far away as the first threshold. -/
theorem le_liminf_overlap_first_ratio :
    17 / 8 ≤ liminf (fun n : ℕ ↦ (overlapSuperRadius n n - 1) / (firstRadius n n - 1)) atTop := by
  have h := tendsto_scaled_necklaceRadius.div tendsto_scaled_firstRadius_equal
    (by positivity : 4 * π ^ 2 ≠ 0)
  rw [show 17 * π ^ 2 / 2 / (4 * π ^ 2) = 17 / 8 by field_simp; ring] at h
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop ratio_bounded)
  filter_upwards [h.eventually (lt_mem_nhds ha), eventually_ge_atTop 7] with n he hn
  have hn' : 0 < n := by omega
  have hp := one_lt_firstRadius (admissible_of_seven_le hn hn)
  rw [Pi.div_apply, mul_div_mul_left _ _ (by positivity : (n : ℝ) ^ 2 ≠ 0)] at he
  exact he.le.trans (div_le_div_of_nonneg_right
    (sub_le_sub_right (necklaceRadius_le_overlapSuperRadius hn) _) (sub_pos.mpr hp).le)

end TDCSG.Supercritical

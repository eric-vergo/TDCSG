/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.QuadraticLower
public import TDCSG.Supercritical.Necklace
import TDCSG.CriticalRadius.UniformUpperBound
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.RadiusLens
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A strict gap between the first and overlap thresholds

For equal large orders the first infinite orbit appears strictly before all overlap
orbits are infinite. The four-block critical radius estimate gives the upper bound.
A finite orbit consisting of two regular polygons gives the obstruction.
-/

public section

open Complex
open scoped Real

namespace TDCSG.Supercritical

variable {n : ℕ}

/-- The lens branching bound and the four-block upper bound in terms of a half-angle. -/
theorem firstRadius_equal_bounds (hn : 25 ≤ n) :
    √(1 + 8 * Real.sin (π / n) ^ 2) ≤ firstRadius n n ∧
    firstRadius n n ≤ √(1 + 8 * Real.sin (π / n) ^ 2) + 4352 * Real.sin (π / n) ^ 4 := by
  let u := exp (-(2 * π * I / n))
  have hu : ‖u‖ = 1 := norm_exp_rotationAngle n
  have hre : u.re = 1 - 2 * Real.sin (π / n) ^ 2 := by
    rw [show u = exp (((-(2 * (π / n)) : ℝ) : ℂ) * I) by unfold u; push_cast; ring_nf,
      exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul_eq_one_sub]
  have h₁ : ‖1 - u‖ ^ 2 = 4 * Real.sin (π / n) ^ 2 := by
    rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, hu]
    simp [hre]
    ring
  have h₂ : ‖2 - u‖ = √(1 + 8 * Real.sin (π / n) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, hu]
    simp [hre]
    ring
  have he : 272 * ‖1 - u‖ ^ 4 = 4352 * Real.sin (π / n) ^ 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h₁]
    ring
  rw [firstRadius_eq_criticalRadius, ← h₂, ← he]
  exact ⟨norm_two_sub_exp_le_criticalRadius
    (CriticalRadius.infiniteRadii_nonempty_iff.mpr (.inr (by omega))),
    CriticalRadius.criticalRadius_le_norm_two_sub_exp_add hn⟩

/-- The polygon orbit forces a lower bound on the overlap threshold. -/
theorem necklaceRadius_le_overlapSuperRadius (hn : 7 ≤ n) :
    necklaceRadius n ≤ overlapSuperRadius n n := by
  have h := admissible_of_seven_le hn hn
  have hs := (secant_lt_firstRadius h (by omega)).trans_le (firstRadius_le_overlapSuperRadius h)
  rw [min_self] at hs
  exact le_of_not_gt fun hlt ↦ necklace_not_allInfinite (by omega) hs hlt _
    (.inr (.inr rfl)) (allInfinite_overlap_sInf h)

private theorem half_angle_bounds (hn : 110 ≤ n) :
    4 / (n : ℝ) ^ 2 ≤ Real.sin (π / n) ^ 2 ∧ Real.sin (π / n) ^ 2 ≤ 1 / 1210 := by
  have hn' : (110 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have ht : 0 < π / n := by positivity
  have ht' : π / n ≤ π / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hlo : 2 / (n : ℝ) ≤ Real.sin (π / n) := by
    rw [show 2 / (n : ℝ) = 2 / π * (π / n) by field_simp]
    exact Real.mul_le_sin ht.le ht'
  have hhi : Real.sin (π / n) ≤ 3.15 / 110 :=
    (Real.sin_lt ht).le.trans (div_le_div₀ (by norm_num) Real.pi_lt_d2.le (by norm_num) hn')
  constructor
  · have h := pow_le_pow_left₀ (by positivity) hlo 2
    rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  · exact (pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ 2 / n).trans hlo) hhi 2).trans
      (by norm_num)

private theorem half_angle_le_necklace (hn : 110 ≤ n) :
    1 + 42 / 5 * Real.sin (π / n) ^ 2 ≤ necklaceRadius n := by
  let t := Real.sin (π / n) ^ 2
  let c := Real.cos (π / n)
  have hc : 3 / 4 ≤ c := CriticalRadius.three_quarters_le_cos_pi_div (by omega)
  have hct : t + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsec : 1 + t ≤ c⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by nlinarith : 0 < c ^ 2), show c ^ 2 = 1 - t by linarith]
    nlinarith [sq_nonneg t]
  have ht : 0 ≤ t := sq_nonneg _
  have ht' : t ≤ 1 / 1210 := (half_angle_bounds hn).2
  rw [necklaceRadius, Real.le_sqrt (by positivity) (by positivity)]
  change (1 + 42 / 5 * t) ^ 2 ≤ c⁻¹ ^ 2 + 16 * t
  nlinarith [mul_le_mul_of_nonneg_right ht' ht]

/-- The first and overlap thresholds are separated by an explicit inverse-square gap. -/
theorem firstRadius_add_three_div_sq_lt_overlapSuperRadius (hn : 110 ≤ n) :
    firstRadius n n + 3 / (n : ℝ) ^ 2 < overlapSuperRadius n n := by
  let t := Real.sin (π / n) ^ 2
  obtain ⟨hlo, hhi⟩ := half_angle_bounds hn
  have ht : 0 ≤ t := sq_nonneg _
  have hu : √(1 + 8 * t) ≤ 1 + 4 * t := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg t]⟩
  have hf : firstRadius n n ≤ 1 + 38 / 5 * t := by
    have h₁ := (firstRadius_equal_bounds (n := n) (by omega)).2
    rw [show 4 = 2 * 2 by rfl, pow_mul] at h₁
    change firstRadius n n ≤ √(1 + 8 * t) + 4352 * t ^ 2 at h₁
    change t ≤ 1 / 1210 at hhi
    nlinarith [mul_le_mul_of_nonneg_right hhi ht]
  refine lt_of_lt_of_le ?_ ((half_angle_le_necklace hn).trans
    (necklaceRadius_le_overlapSuperRadius (by omega)))
  change 4 / (n : ℝ) ^ 2 ≤ t at hlo
  change firstRadius n n + 3 / (n : ℝ) ^ 2 < 1 + 42 / 5 * t
  have hn₀ : 0 < n := by omega
  simp only [div_eq_mul_inv] at hlo ⊢
  linarith [show 0 < ((n : ℝ) ^ 2)⁻¹ by positivity]

/-- For equal large orders the first, overlap and union thresholds are all distinct. -/
theorem equal_order_thresholds (hn : 111 ≤ n) :
    1 < firstRadius n n ∧ firstRadius n n < overlapSuperRadius n n ∧
    overlapSuperRadius n n < 2 ∧ superRadius n n = 2 := by
  obtain ⟨h₁, -, hu, h₂, ht⟩ := large_order_thresholds hn hn
  exact ⟨h₁, lt_of_le_of_lt (le_add_of_nonneg_right (by positivity))
    (firstRadius_add_three_div_sq_lt_overlapSuperRadius (by omega)), hu.trans_lt h₂, ht⟩

end TDCSG.Supercritical

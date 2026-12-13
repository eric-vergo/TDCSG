/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Closed lens returns at the secant bound

At or below the secant of half a step, a nontrivial power can return to the closed lens
only at the intersection of the two boundary circles. This includes the equality case.
-/

public section

open Complex Metric
open scoped Real ComplexConjugate

namespace TDCSG.CriticalRadius

variable {n : ℕ} {x c d u : ℂ} {r : ℝ}

/-- A lower bound on the cosine of a half-step at orders at least five. -/
theorem three_quarters_le_cos_pi_div (hn : 5 ≤ n) : 3 / 4 ≤ Real.cos (π / n) := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ π / (n : ℝ)) (show π / 5 ≤ π by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn))
  rw [Real.cos_pi_div_five] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg (5 : ℝ)]

/-- Among nonidentity roots of unity the adjacent roots have maximal real part. -/
theorem re_turn_le (hn : 3 ≤ n) (hu : u ^ n = 1) (hne : u ≠ 1) :
    u.re ≤ Real.cos (2 * (π / n)) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨k, hk, rfl⟩ := (isPrimitiveRoot_factor (by omega : n ≠ 0)).eq_pow_of_pow_eq_one hu
  have hk₀ : k ≠ 0 := by rintro rfl; simp at hne
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk₀
  have hk₂ : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let a := π / n
  have ha : 0 < a := by unfold a; positivity
  have ha' : n * a = π := by unfold a; field_simp
  let t := 2 * k * a
  have hlo : 2 * a ≤ t := by unfold t; nlinarith
  have hhi : 2 * a ≤ 2 * π - t := by unfold t; nlinarith
  rw [Letter.factor, ← exp_nat_mul, show (k : ℂ) * -(2 * π * I / n) = ((-t : ℝ) : ℂ) * I by
    unfold t a
    push_cast
    ring, exp_ofReal_mul_I_re, Real.cos_neg]
  rcases le_total t π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h hlo
  · rw [← Real.cos_two_pi_sub t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hhi

private theorem norm_one_add_turn (hn : 5 ≤ n) (hu : u ^ n = 1) (hne : u ≠ 1) :
    ‖1 + u‖ ≤ 2 * Real.cos (π / n) := by
  have h := re_turn_le (by omega) hu hne
  rw [Real.cos_two_mul] at h
  apply (pow_le_pow_iff_left₀ (norm_nonneg _)
    (by linarith [three_quarters_le_cos_pi_div hn]) two_ne_zero).mp
  rw [← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_one,
    norm_eq_one_of_pow_eq_one hu (by omega), one_mul, conj_re]
  linarith

/-- When a nonidentity power takes one point of the closed lens to another, both
points have to lie on both boundary circles at or below the secant bound. -/
theorem dist_eq_of_lens_return (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹)
    (hcd : dist d c = 2) (hu : u ^ n = 1) (hne : u ≠ 1)
    (hx : x ∈ closedBall c r) (hy : x ∈ closedBall d r)
    (hz : c + u * (x - c) ∈ closedBall d r) :
    dist x c = r ∧ dist x d = r ∧ dist (c + u * (x - c)) d = r := by
  let z := x - c
  let w := d - c
  have hw : ‖w‖ = 2 := by rw [← dist_eq_norm]; exact hcd
  have h₁ : ‖z‖ ≤ r := by rw [← dist_eq_norm]; exact hx
  have hb (t : ℂ) (ht : ‖t‖ = ‖z‖) :
      ‖t - w‖ ^ 2 = ‖z‖ ^ 2 + 4 - 2 * (t * conj w).re := by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, ht, hw]
    norm_num
  have h₂ := hb z rfl
  have h₃ := hb (u * z) (by rw [norm_mul, norm_eq_one_of_pow_eq_one hu (by omega), one_mul])
  rw [show z - w = x - d by unfold z w; abel, ← dist_eq_norm] at h₂
  rw [show u * z - w = c + u * (x - c) - d by unfold z w; abel, ← dist_eq_norm] at h₃
  have he := re_le_norm ((1 + u) * z * conj w)
  rw [norm_mul, norm_mul, norm_conj, hw, add_mul, one_mul, add_mul, add_re] at he
  have h₄ := mul_le_mul_of_nonneg_right (norm_one_add_turn hn hu hne) (norm_nonneg z)
  have hc := three_quarters_le_cos_pi_div hn
  have hp : 0 < Real.cos (π / n) := by linarith
  have hr' : r * Real.cos (π / n) ≤ 1 := (le_div_iff₀ hp).mp (by rwa [one_div])
  have h₅ : r ≤ 2 * Real.cos (π / n) := by nlinarith [norm_nonneg z]
  have h₆ := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hy) 2
  have h₇ := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz) 2
  have hzc : ‖z‖ = r := by
    by_contra hne'
    have hl := lt_of_le_of_ne h₁ hne'
    linarith [mul_pos (sub_pos.mpr hl)
      (show 0 < 4 * Real.cos (π / n) - r - ‖z‖ by linarith)]
  rw [hzc] at h₂ h₃ he h₄
  refine ⟨by rw [dist_eq_norm]; exact hzc, ?_, ?_⟩
  · exact (mem_closedBall.mp hy).antisymm
      ((sq_le_sq₀ (by linarith [norm_nonneg z] : 0 ≤ r) dist_nonneg).mp (by linarith))
  · exact (mem_closedBall.mp hz).antisymm
      ((sq_le_sq₀ (by linarith [norm_nonneg z] : 0 ≤ r) dist_nonneg).mp (by linarith))

end TDCSG.CriticalRadius

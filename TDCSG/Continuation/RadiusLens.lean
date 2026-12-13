/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic
import TDCSG.CriticalRadius.QuarticCosets

/-!
# No return to the open lens at small radii

Two rays from a disk center to points in the open lens cannot differ by a
nontrivial power of the turn at or below the secant bound.
-/

public section

open Complex Metric TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Continuation

variable {n : ℕ} {x c d u : ℂ} {r : ℝ}

private theorem cos_lower (hn : 5 ≤ n) : 3 / 4 ≤ Real.cos (π / n) := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ π / (n : ℝ)) (show π / 5 ≤ π by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn))
  rw [Real.cos_pi_div_five] at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg (5 : ℝ)]

private theorem re_turn_le (hn : 5 ≤ n) (hu : u ^ n = 1) (hne : u ≠ 1) :
    u.re ≤ Real.cos (2 * (π / n)) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨k, hk, rfl⟩ := (isPrimitiveRoot_factor (by omega : n ≠ 0)).eq_pow_of_pow_eq_one hu
  have hk₀ : k ≠ 0 := by rintro rfl; simp at hne
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk₀
  have hk₂ : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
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
  have h := re_turn_le hn hu hne
  rw [Real.cos_two_mul] at h
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith [cos_lower hn]) two_ne_zero).mp
  rw [← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_one,
    norm_eq_one_of_pow_eq_one hu (by omega), one_mul, conj_re]
  linarith

/-- A nonidentity turn cannot take a point in the overlap to another point there. -/
theorem notMem_ball_of_lens_turn (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹)
    (hcd : dist d c = 2) (hu : u ^ n = 1) (hne : u ≠ 1)
    (hx : x ∈ ball c r) (hy : x ∈ ball d r) : c + u * (x - c) ∉ ball d r := by
  intro hz
  let z := x - c
  let w := d - c
  have hw : ‖w‖ = 2 := by rw [← dist_eq_norm]; exact hcd
  have h₁ : ‖z‖ < r := by rw [← dist_eq_norm]; exact hx
  have hb (t : ℂ) (ht : ‖t‖ = ‖z‖) (hm : ‖t - w‖ < r) :
      ‖z‖ ^ 2 + 4 - r ^ 2 < 2 * (t * conj w).re := by
    have hh := pow_lt_pow_left₀ hm (norm_nonneg _) two_ne_zero
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, ht, hw] at hh
    linarith
  have h₂ := hb z rfl (by
    rw [show z - w = x - d by unfold z w; abel, ← dist_eq_norm]
    exact hy)
  have h₃ := hb (u * z) (by rw [norm_mul, norm_eq_one_of_pow_eq_one hu (by omega), one_mul])
    (by rw [show u * z - w = c + u * (x - c) - d by unfold z w; abel, ← dist_eq_norm]; exact hz)
  have he := re_le_norm ((1 + u) * z * conj w)
  rw [norm_mul, norm_mul, norm_conj, hw, add_mul, one_mul, add_mul, add_re] at he
  have h₄ := mul_le_mul_of_nonneg_right (norm_one_add_turn hn hu hne) (norm_nonneg z)
  have hc := cos_lower hn
  have hp : 0 < Real.cos (π / n) := by linarith
  have hr' : r * Real.cos (π / n) ≤ 1 := (le_div_iff₀ hp).mp (by rwa [one_div])
  have h₅ : r ≤ 2 * Real.cos (π / n) := by nlinarith [norm_nonneg z]
  linarith [mul_nonneg (sub_nonneg.mpr h₁.le)
    (show 0 ≤ 4 * Real.cos (π / n) - r - ‖z‖ by linarith)]

end TDCSG.Continuation

end

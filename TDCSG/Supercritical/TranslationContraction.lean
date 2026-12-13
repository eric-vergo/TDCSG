/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Translations
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Shrinking local translations

If a signed power of the common rotation is close to the identity, subtracting its image
from a vector shrinks that vector. In the recursion for the resulting translations, the
second move starts at most one old step length farther out. The geometric series of these
lengths bounds the radial margin for every stage.
-/

public section

open Complex
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {q u w : ℂ} {d : ℝ}

private def Steps (m n : ℕ) (q w : ℂ) (d : ℝ) : Prop :=
  ∀ (k : ℕ) {z : ℂ} {r : ℝ}, ‖z‖ + d ≤ r →
    z + q ^ k * w ∈ orbit m n r r z ∧ z - q ^ k * w ∈ orbit m n r r z

private theorem Steps.shrink (h : Steps m n q w d) (hq : ‖q‖ = 1)
    (hu : ∃ j : ℕ, u = q ^ j ∨ u = -(q ^ j)) :
    Steps m n q ((1 - u) * w) (d + ‖w‖) := by
  obtain ⟨j, hj⟩ := hu
  intro k z r hz
  have hb : ‖q ^ k * w‖ = ‖w‖ := by rw [norm_mul, norm_pow, hq, one_pow, one_mul]
  obtain ⟨hp, hm⟩ := h k (z := z) (r := r) (by linarith [norm_nonneg w])
  have hnext {x : ℂ} (hx : x ∈ orbit m n r r z) (hxr : ‖x‖ ≤ ‖z‖ + ‖w‖) :
      x + q ^ k * u * w ∈ orbit m n r r z ∧ x - q ^ k * u * w ∈ orbit m n r r z := by
    have hs := h (k + j) (z := x) (r := r) (by linarith)
    rw [CriticalRadius.orbit_eq_of_mem hx, pow_add] at hs
    rcases hj with rfl | rfl
    · exact hs
    · simpa only [mul_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] using hs.symm
  have ha := (hnext hp (by rw [← hb]; exact norm_add_le _ _)).2
  have hs := (hnext hm (by rw [← hb]; exact norm_sub_le _ _)).1
  constructor
  · convert ha using 1
    ring
  · convert hs using 1
    ring

/-- Arbitrarily small translations in every common-root direction, with a radial margin
independent of the required precision. -/
theorem exists_small_translations (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hu : ∃ j : ℕ, u = exp (-(2 * π * I / Nat.lcm m n)) ^ j ∨
      u = -(exp (-(2 * π * I / Nat.lcm m n)) ^ j))
    (hpos : 0 < ‖1 - u‖) (hlt : ‖1 - u‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ε ∧ ∀ (k : ℕ) {z : ℂ} {r : ℝ},
      ‖z‖ + (20 + 8 / (1 - ‖1 - u‖)) ≤ r →
      z + exp (-(2 * π * I / Nat.lcm m n)) ^ k * w ∈ orbit m n r r z := by
  let q := exp (-(2 * π * I / Nat.lcm m n))
  obtain ⟨v, hv, hvb, hs⟩ := exists_local_translations hm hn
  have hd := sub_pos.mpr hlt
  have hsteps (l : ℕ) : Steps m n q ((1 - u) ^ l * v)
      (20 + (‖v‖ - ‖(1 - u) ^ l * v‖) / (1 - ‖1 - u‖)) := by
    induction l with
    | zero => simpa using (show Steps m n q v 20 from hs)
    | succ l ih =>
      rw [pow_succ', mul_assoc, norm_mul (1 - u)]
      convert ih.shrink (norm_exp_rotationAngle _) hu using 1
      field_simp
      ring
  have hvp := norm_pos_iff.mpr hv
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (div_pos hε hvp) hlt
  refine ⟨(1 - u) ^ l * v, mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hpos)) hv, ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    exact (lt_div_iff₀ hvp).mp hl
  intro k z r hz
  refine (hsteps l k (le_trans ?_ hz)).1
  gcongr
  linarith [norm_nonneg ((1 - u) ^ l * v)]

end TDCSG.Supercritical

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.TranslationContraction
public import TDCSG.Supercritical.ContractionAngle

import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.DiskUnion
import TDCSG.Supercritical.DescentAngle

/-!
# Dense motion in the core

At each step choose the common-root direction nearest the target. Outside twice the
step length the squared distance drops by at least the squared step length. All moves
therefore start within the initial distance of the target.
-/

public section

open Complex Metric
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {x : ℂ}

private theorem approach {L : ℕ} (hL : 3 ≤ L) {w y : ℂ} (hw : w ≠ 0)
    (hy : ‖y‖ ≤ 3) (hx : ‖y - x‖ ≤ 6)
    (hs : ∀ (k : ℕ) {z : ℂ}, ‖z‖ ≤ 9 →
      z + exp (-(2 * π * I / L)) ^ k * w ∈ orbit m n r r z) :
    ∃ z ∈ orbit m n r r x, ‖y - z‖ < 2 * ‖w‖ := by
  have hw' := norm_pos_iff.mpr hw
  obtain ⟨N, hN⟩ := exists_nat_gt (‖y - x‖ ^ 2 / ‖w‖ ^ 2)
  replace hN := (div_lt_iff₀ (by positivity : 0 < ‖w‖ ^ 2)).mp hN
  induction N generalizing x with
  | zero => norm_num at hN; exact absurd hN (sq_nonneg _).not_gt
  | succ N ih =>
    by_cases h : ‖y - x‖ < 2 * ‖w‖
    · exact ⟨x, mem_orbit_self _ _ _ _ _, h⟩
    have hbound : ‖x‖ ≤ 9 := by
      linarith [norm_sub_le y (y - x), show ‖y - (y - x)‖ = ‖x‖ by simp]
    obtain ⟨k, hk⟩ := exists_nearest_power hL (y - x) w
    let z := x + exp (-(2 * π * I / L)) ^ k * w
    have hz : z ∈ orbit m n r r x := hs k hbound
    have hdrop : ‖y - z‖ ^ 2 + ‖w‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
      unfold z
      rw [← sub_sub]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) hw'.le]
    rw [← CriticalRadius.orbit_eq_of_mem hz]
    apply ih (x := z)
    · nlinarith [norm_nonneg (y - x)]
    · push_cast at hN
      linarith

/-- Above the explicit radius bound, the orbit of any seed in the radius-two core
approximates the whole core for each noncrystallographic common order. -/
theorem core_subset_closure_orbit (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h : m.lcm n = 5 ∨ 7 ≤ m.lcm n)
    (hr : 29 + 8 / (1 - ‖1 - contraction (m.lcm n)‖) ≤ r) (hx : x ∈ diskUnion 2 2) :
    diskUnion 2 2 ⊆ closure (orbit m n r r x) := by
  obtain ⟨hu, hpos, hlt⟩ := contraction_spec h
  have hL : 3 ≤ m.lcm n := hm.trans (Nat.le_of_dvd
    (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left m n))
  intro y hy
  have hx' := norm_le_of_mem_diskUnion hx
  have hy' := norm_le_of_mem_diskUnion hy
  norm_num at hx' hy'
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨w, hw, hεw, hs⟩ := exists_small_translations hm hn hu hpos hlt (half_pos hε)
  obtain ⟨z, hz, hd⟩ := approach (m := m) (n := n) (r := r) (x := x) hL hw hy'
    (by linarith [norm_sub_le y x]) (fun k _ h ↦ hs k (by linarith))
  exact ⟨z, hz, by rw [dist_eq_norm]; linarith⟩

end TDCSG.Supercritical

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
import TDCSG.SmallRadii
import TDCSG.Supercritical.LargeOverlapGeometry
import TDCSG.Supercritical.DescentAngle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Reaching a thin central rectangle from the closed overlap

Write `H = r ^ 2 - 1`. The first turn preserves one distance, so the change in the
square of the opposite distance is twice the change in squared norm. Near the origin
this gains a factor of `√H` over the chord estimate. The second turn aims directly at
zero, giving a real part of order `H` and an imaginary part of order `√H`.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n k : ℕ} {r H t : ℝ} {c d p x y : ℂ}

private theorem angle_bound (hk : 0 < k) (hm : k ≤ m) (hH : 0 ≤ H)
    (h : 40000 / (k : ℝ) ^ 2 ≤ H) : π / m ≤ √H / 60 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : 200 / (k : ℝ) ≤ √H := by
    rw [Real.le_sqrt (by positivity) hH, div_pow]
    norm_num
    exact h
  calc
    _ ≤ π / k := div_le_div_of_nonneg_left Real.pi_pos.le hk' (by exact_mod_cast hm)
    _ ≤ (200 / k) / 60 := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) hk'.le
    _ ≤ _ := by gcongr

private theorem sum_dist_sq (hd : ‖d‖ = 1) (hcd : c = -d) (z : ℂ) :
    dist z c ^ 2 + dist z d ^ 2 = 2 * (‖z‖ ^ 2 + 1) := by
  rw [hcd, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, parallelogram_law_with_norm ℝ,
    hd, one_pow]

/-- The rounded first turn keeps the squared distance from the opposite centre close
to one. The errors in the two squared norms are compared on the same circle. -/
private theorem opposite_error (hd : ‖d‖ = 1) (hcd : c = -d) (hH : 0 ≤ H)
    (hyc : dist y c ^ 2 ≤ 1 + H) (hyd : dist y d = 1) (he : dist x c = dist y c)
    (hxy : dist x y ≤ √H / 30) : |dist x d ^ 2 - 1| ≤ H / 9 := by
  have hx := sum_dist_sq hd hcd x
  have hy := sum_dist_sq hd hcd y
  rw [he] at hx
  rw [hyd] at hy
  have hy' : ‖y‖ ≤ 3 * √H / 4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [Real.sq_sqrt hH]
  have hn : |‖x‖ - ‖y‖| ≤ √H / 30 := by
    rw [dist_eq_norm] at hxy
    exact (abs_norm_sub_norm_le _ _).trans hxy
  have hp : ‖x‖ + ‖y‖ ≤ 8 * √H / 5 := by
    linarith [(abs_le.mp hn).2, Real.sqrt_nonneg H]
  rw [show dist x d ^ 2 - 1 = 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2) by linarith,
    sq_sub_sq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  calc
    _ ≤ 2 * (8 * √H / 5 * (√H / 30)) := by gcongr
    _ ≤ _ := by nlinarith [Real.sq_sqrt hH]

private theorem radial_error (ht : 0 ≤ t) (hH : H ≤ 3) (he : |t ^ 2 - 1| ≤ H / 9) :
    |t - 1| ≤ H / 16 := by
  have hlo : 4 / 5 ≤ t := by nlinarith [(abs_le.mp he).1]
  have h : |t - 1| * (1 + t) ≤ H / 9 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 1 + t), ← abs_mul,
      show (t - 1) * (1 + t) = t ^ 2 - 1 by ring]
    exact he
  linarith [abs_nonneg (t - 1), mul_le_mul_of_nonneg_left hlo (abs_nonneg (t - 1))]

/-- Aim the second turn at zero from the actual point reached by the first turn. -/
private theorem second_power (hn : 3 ≤ n) (hd : ‖d‖ = 1) (hH : H ∈ Icc (0 : ℝ) 3)
    (ha : π / n ≤ √H / 60) (he : |dist x d ^ 2 - 1| ≤ H / 9) (hx : dist x d ≤ 2) :
    ∃ j : ℕ, ‖(rotation n d)^[j] x‖ ^ 2 ≤ H / 64 := by
  obtain ⟨j, hj⟩ := exists_nearest_power_cos hn (0 - d) (x - d)
  have hi := (sq_le_sq₀ (abs_nonneg _) (by linarith [hH.1] : 0 ≤ H / 16)).mpr
    (radial_error dist_nonneg hH.2 he)
  rw [sq_abs] at hi
  have hang := (sq_le_sq₀ (by positivity) (by positivity)).mpr ha
  have hc := Real.one_sub_sq_div_two_le_cos (x := π / n)
  have hcos : 1 - H / 7200 ≤ Real.cos (π / n) := by
    nlinarith [Real.sq_sqrt hH.1]
  refine ⟨j, ?_⟩
  rw [← dist_zero_right, iterate_rotation, dist_comm, dist_eq_norm, ← sub_sub]
  apply hj.trans
  rw [zero_sub, norm_neg, hd, ← dist_eq_norm]
  nlinarith [mul_le_mul_of_nonneg_left hcos (dist_nonneg (x := x) (y := d)),
    mul_le_mul_of_nonneg_right hx hH.1, mul_le_mul_of_nonneg_right hH.2 hH.1]

private theorem inside_box (hd : d = 1 ∨ d = -1) (hH : 0 ≤ H)
    (he : |dist x d ^ 2 - 1| ≤ H / 9) (hx : ‖x‖ ^ 2 ≤ H / 64) :
    |x.re| ≤ H / 8 ∧ |x.im| ≤ √H / 8 := by
  constructor
  · rw [dist_eq_norm] at he
    rw [abs_le] at he ⊢
    rcases hd with rfl | rfl <;>
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im,
        neg_re, neg_im] at he hx <;> constructor <;> nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  · apply (abs_im_le_norm x).trans
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [Real.sq_sqrt hH]

private theorem two_turns {S : Set ℂ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hr : 1 < r) (hr' : r ≤ 2) (hH : H = r ^ 2 - 1)
    (ha : π / m ≤ √H / 60) (hb : π / n ≤ √H / 60)
    (hd : d = 1 ∨ d = -1) (hcd : c = -d)
    (hA : MapsTo (diskRotation m c r) S S) (hB : MapsTo (diskRotation n d r) S S)
    (hp : p ∈ S) (hlo : 1 ≤ dist p c) (hhi : dist p c ≤ r) :
    ∃ z ∈ S, |z.re| ≤ H / 8 ∧ |z.im| ≤ √H / 8 := by
  have h : H ∈ Icc (0 : ℝ) 3 := ⟨by nlinarith, by nlinarith⟩
  have hd' : ‖d‖ = 1 := by rcases hd with rfl | rfl <;> simp
  obtain ⟨i, y, hyc, hyd, hi⟩ :=
    exists_turn_near_unit_circle hm hd' hcd hlo (hhi.trans hr')
  let x := (rotation m c)^[i] p
  have hx : x ∈ S := by
    rw [show x = (diskRotation m c r)^[i] p from
      (iterate_diskRotation_of_mem (mem_closedBall.mpr hhi) i).symm]
    exact hA.iterate i hp
  have hxy : dist x y ≤ √H / 30 := by
    refine hi.trans ?_
    have hb' := mul_le_mul (hhi.trans hr') ha (by positivity) (by norm_num)
    linarith
  have he : |dist x d ^ 2 - 1| ≤ H / 9 := by
    apply opposite_error hd' hcd h.1 _ hyd _ hxy
    · rw [hyc]
      linarith [pow_le_pow_left₀ dist_nonneg hhi 2]
    · exact (dist_of_mem_rotOrbit (n := m) (z := p) ⟨i, rfl⟩).trans hyc.symm
  have hxd : dist x d ≤ r := by
    apply (sq_le_sq₀ dist_nonneg (by linarith : 0 ≤ r)).mp
    linarith [(abs_le.mp he).2, h.1]
  obtain ⟨j, hj⟩ := second_power hn hd' h hb he (hxd.trans hr')
  refine ⟨_, hB.iterate j hx, ?_⟩
  rw [iterate_diskRotation_of_mem (mem_closedBall.mpr hxd)]
  apply inside_box hd h.1 _ hj
  rwa [dist_of_mem_rotOrbit (n := n) (c := d) (z := x) (y := (rotation n d)^[j] x) ⟨j, rfl⟩]

/-- A quadratic margin above tangency suffices to reach the thin central rectangle.
Both rotations can be applied even when the seed lies on the rim of either disk. -/
theorem orbit_meets_quadratic_box (hm : 7 ≤ m) (hn : 7 ≤ n) (hr : 1 < r) (hr' : r ≤ 2)
    (h : 40000 / (min m n : ℕ) ^ 2 ≤ r ^ 2 - 1) (hp : p ∈ overlap r) :
    ∃ z ∈ orbit m n r r p, |z.re| ≤ (r ^ 2 - 1) / 8 ∧ |z.im| ≤ √(r ^ 2 - 1) / 8 := by
  have hA : MapsTo (genA m r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hx ↦ apply_mem_orbit (permA_mem_GG m n r r) hx
  have hB : MapsTo (genB n r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hx ↦ apply_mem_orbit (permB_mem_GG m n r r) hx
  have ha := angle_bound (by omega : 0 < min m n) (min_le_left _ _) (by nlinarith) h
  have hb := angle_bound (by omega : 0 < min m n) (min_le_right _ _) (by nlinarith) h
  rcases le_total 1 (dist p leftCenter) with hl | hl
  · exact two_turns (by omega) (by omega) hr hr' rfl ha hb (.inl rfl) rfl hA hB
      (mem_orbit_self _ _ _ _ _) hl hp.1
  · have hd : dist rightCenter leftCenter = 2 := by
      norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
    have hrp : 1 ≤ dist p rightCenter := by
      linarith [dist_triangle_left rightCenter leftCenter p]
    exact two_turns (by omega) (by omega) hr hr' rfl hb ha (.inr rfl)
      (by simp [rightCenter]) hB hA (mem_orbit_self _ _ _ _ _) hrp hp.2

end TDCSG.Supercritical

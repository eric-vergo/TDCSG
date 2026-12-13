/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
import TDCSG.Supercritical.DescentAngle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two turns from the overlap to a neighbourhood of zero

Starting in the closed overlap, choose the more distant centre first. Its circle through
the seed meets the unit circle about the other centre. Rounding the two turns that would
take the seed via this intersection to zero costs at most three times the larger half-step.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n k : ℕ} {r : ℝ} {c d p q : ℂ}

/-- On a circle through the seed, the chord error of a nearest power is bounded by
the length of an arc of half a step. -/
private theorem turn_error (hm : 3 ≤ m) (he : dist q c = dist p c) :
    ∃ i : ℕ, dist ((rotation m c)^[i] p) q ≤ dist p c * (π / m) := by
  obtain ⟨i, hi⟩ := exists_nearest_power_cos hm (q - c) (p - c)
  refine ⟨i, (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  rw [iterate_rotation, dist_comm, dist_eq_norm, ← sub_sub, dist_eq_norm]
  rw [dist_eq_norm, dist_eq_norm] at he
  rw [he] at hi
  apply hi.trans
  linarith [mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x := π / m)) (sq_nonneg ‖p - c‖)]

/-- Along a semicircle about the opposite centre the distance from the first centre
ranges from one to three. -/
private theorem intermediate_point (hd : ‖d‖ = 1) (hcd : c = -d)
    (hlo : 1 ≤ dist p c) (hhi : dist p c ≤ 2) :
    ∃ q : ℂ, dist q c = dist p c ∧ dist q d = 1 := by
  let f : ℝ → ℂ := fun t ↦ d - d * exp (t * I)
  have hc : Continuous fun t ↦ dist (f t) c := by unfold f; fun_prop
  have h₀ : dist (f 0) c = 1 := by simp [f, hcd, hd]
  have hπ : dist (f π) c = 3 := by
    rw [dist_eq_norm, hcd, show f π - -d = 3 * d by
      unfold f; rw [exp_pi_mul_I]; ring, norm_mul, hd]
    norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le hc.continuousOn
    (show dist p c ∈ Icc (dist (f 0) c) (dist (f π) c) by
      rw [h₀, hπ]; exact ⟨hlo, by linarith⟩)
  refine ⟨f t, ht, ?_⟩
  simp [f, hd]

/-- A nearest turn takes the seed close to the unit circle about the opposite centre.
The target on that circle retains the original distance from the turning centre. -/
theorem exists_turn_near_unit_circle (hm : 3 ≤ m) (hd : ‖d‖ = 1) (hcd : c = -d)
    (hlo : 1 ≤ dist p c) (hhi : dist p c ≤ 2) :
    ∃ i : ℕ, ∃ y : ℂ, dist y c = dist p c ∧ dist y d = 1 ∧
      dist ((rotation m c)^[i] p) y ≤ dist p c * (π / m) := by
  obtain ⟨y, hyc, hyd⟩ := intermediate_point hd hcd hlo hhi
  obtain ⟨i, hi⟩ := turn_error hm hyc
  exact ⟨i, y, hyc, hyd, hi⟩

private theorem two_turns {S : Set ℂ} (hk : 3 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hr : 1 + 7 / (k : ℝ) ≤ r) (hr' : r ≤ 2) (hd : ‖d‖ = 1) (hcd : c = -d)
    (hA : MapsTo (diskRotation m c r) S S) (hB : MapsTo (diskRotation n d r) S S)
    (hp : p ∈ S) (hlo : 1 ≤ dist p c) (hhi : dist p c ≤ r) :
    ∃ z ∈ S, ‖z‖ < 10 / (k : ℝ) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have angle {l : ℕ} (hl : k ≤ l) : π / l ≤ π / k :=
    div_le_div_of_nonneg_left Real.pi_pos.le hk₀ (by exact_mod_cast hl)
  obtain ⟨i, y, _, hyd, hi⟩ :=
    exists_turn_near_unit_circle (hk.trans hm) hd hcd hlo (hhi.trans hr')
  let x := (rotation m c)^[i] p
  have hx : x ∈ S := by
    rw [show x = (diskRotation m c r)^[i] p from
      (iterate_diskRotation_of_mem (mem_closedBall.mpr hhi) i).symm]
    exact hA.iterate i hp
  have hxy : dist x y ≤ 2 * (π / k) :=
    hi.trans (mul_le_mul (hhi.trans hr') (angle hm) (by positivity) (by norm_num))
  have hxd : dist x d ≤ r := by
    have he : 2 * (π / k) ≤ 7 / k := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) hk₀.le
    linarith [dist_triangle x y d]
  obtain ⟨j, hj⟩ := turn_error (hk.trans hn) (show dist 0 d = dist y d by simp [hd, hyd])
  rw [hyd, one_mul] at hj
  refine ⟨_, hB.iterate j hx, ?_⟩
  rw [iterate_diskRotation_of_mem (mem_closedBall.mpr hxd), ← dist_zero_right]
  calc
    _ ≤ dist ((rotation n d)^[j] x) ((rotation n d)^[j] y) +
        dist ((rotation n d)^[j] y) 0 := dist_triangle _ _ _
    _ = dist x y + dist ((rotation n d)^[j] y) 0 := by
      congr 1
      rw [iterate_rotation, iterate_rotation, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
        ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_pow, norm_exp_rotationAngle,
        one_pow, one_mul]
    _ ≤ 2 * (π / k) + π / k := add_le_add hxy (hj.trans (angle hn))
    _ = (3 * π) / k := by ring
    _ < _ := div_lt_div_of_pos_right (by linarith [Real.pi_lt_d2]) hk₀

/-- Every orbit from the closed overlap reaches a small central ball. The two orders
may differ and either turn may come first. -/
theorem orbit_meets_central_ball (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hr : 1 + 7 / (min m n : ℕ) ≤ r) (hr' : r ≤ 2) (hp : p ∈ overlap r) :
    ∃ z ∈ orbit m n r r p, ‖z‖ < 10 / (min m n : ℕ) := by
  have hA : MapsTo (genA m r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hx ↦ apply_mem_orbit (permA_mem_GG m n r r) hx
  have hB : MapsTo (genB n r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hx ↦ apply_mem_orbit (permB_mem_GG m n r r) hx
  have hd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  rcases le_total 1 (dist p leftCenter) with h | h
  · exact two_turns (le_min hm hn) (min_le_left _ _) (min_le_right _ _) hr hr'
      norm_one rfl hA hB (mem_orbit_self _ _ _ _ _) h hp.1
  · have hb : 1 ≤ dist p rightCenter := by
      linarith [dist_triangle_left rightCenter leftCenter p]
    exact two_turns (le_min hm hn) (min_le_right _ _) (min_le_left _ _) hr hr'
      (by simp [leftCenter]) (by simp [leftCenter, rightCenter]) hB hA
      (mem_orbit_self _ _ _ _ _) hb hp.2

end TDCSG.Supercritical

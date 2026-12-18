/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.MixedHeight
import TDCSG.CriticalRadius.RadiusLens
import TDCSG.SmallRadii

/-!
# The polygon through the other centre

The nearest nontrivial images of the other centre under an order-`m`
turn are at distance `4 sin (π / m)`. Until that contact the polygon
is invariant under both disk turns.
-/

public section

open Set Metric Complex
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {c d : ℂ} {r : ℝ}

namespace PolygonHeight

/-- Every noncentral vertex of the polygon through `d` is at least one
side length from `d`. -/
theorem side_le_dist (hm : 3 ≤ m) (hcd : dist d c = 2)
    {x : ℂ} (hx : x ∈ rotOrbit m c d) (hxd : x ≠ d) :
    4 * Real.sin (π / m) ≤ dist x d := by
  obtain ⟨i, rfl⟩ := hx
  dsimp only at hxd ⊢
  let u := exp (-(2 * π * I / m)) ^ i
  have he : (rotation m c)^[i] d = c + u * (d - c) := iterate_rotation _ _ _ _
  have hu : u ^ m = 1 := by
    unfold u
    rw [← pow_mul, mul_comm i, pow_mul, exp_rotationAngle_pow_self (by omega), one_pow]
  have hu' : u ≠ 1 := by
    intro h
    apply hxd
    rw [he, h, one_mul]
    abel
  have hd := CriticalRadius.re_turn_le hm hu hu'
  rw [Real.cos_two_mul'] at hd
  rw [he, dist_eq_norm, show c + u * (d - c) - d = (u - 1) * (d - c) by ring,
    norm_mul, ← dist_eq_norm d c, hcd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Complex.sq_norm, normSq_sub, normSq_eq_norm_sq,
    norm_eq_one_of_pow_eq_one hu (by omega), normSq_one, map_one, mul_one]
  linarith [Real.sin_sq_add_cos_sq (π / m)]

/-- A closed turn about the other centre fixes the entire polygon below contact. -/
theorem polygon_trap (hm : 3 ≤ m) (hcd : dist d c = 2)
    (hr : r < 4 * Real.sin (π / m)) (n : ℕ) :
    diskPerm m c r ∈ preserving (rotOrbit m c d) ∧
      diskPerm n d r ∈ preserving (rotOrbit m c d) := by
  constructor
  · exact diskPerm_mem_preserving_of_finite (finite_rotOrbit _ _ _)
      fun _ hx _ ↦ rotation_mem_rotOrbit hx
  · apply diskPerm_mem_preserving_of_finite (finite_rotOrbit _ _ _)
    intro x hx hxd
    have he : x = d := by
      by_contra h
      exact hr.not_ge ((side_le_dist hm hcd hx h).trans (mem_closedBall.mp hxd))
    rw [he, rotation_self]
    exact mem_rotOrbit_self _ _ _

end PolygonHeight

/-- Each order gives a polygon obstruction, independently of the other one. -/
theorem four_mul_sin_le_superRadius (h : Admissible m n) :
    4 * Real.sin (π / m) ≤ superRadius m n ∧ 4 * Real.sin (π / n) ≤ superRadius m n := by
  have hall := allInfinite_superRadius h
  have hp : 0 ≤ superRadius m n := by linarith [two_le_superRadius h]
  have hd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  constructor
  · by_contra! hr
    obtain ⟨hA, hB⟩ := PolygonHeight.polygon_trap h.left_le hd hr n
    exact hall.2 _ (.inr (mem_closedBall_self hp)) ((finite_rotOrbit _ _ _).subset
      (orbit_subset (mem_rotOrbit_self _ _ _) hA hB))
  · by_contra! hr
    obtain ⟨hB, hA⟩ := PolygonHeight.polygon_trap h.right_le ((dist_comm _ _).trans hd) hr m
    exact hall.2 _ (.inl (mem_closedBall_self hp)) ((finite_rotOrbit _ _ _).subset
      (orbit_subset (mem_rotOrbit_self _ _ _) hA hB))

end TDCSG.Supercritical

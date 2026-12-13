/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Necklace
import TDCSG.CriticalRadius.Five.Cyclotomic
import TDCSG.Supercritical.Midpoints

/-!
# A four-triangle certificate at the fivefold necklace radius

A fixed word takes each of four midpoint triangles into the closed ball of radius
one half about the origin. Each disk test and the final target pull back to convex
sets. It therefore suffices to check the three vertices of each triangle. Doubling
the coordinates puts all vertices in the existing cyclotomic model.
-/

public section

open Metric Set Complex TDCSG.Five TDCSG.Five.Cyc
open scoped Real goldenRatio

namespace TDCSG.Supercritical

namespace FiveCover

local notation "R" => necklaceRadius 5

/-- The seeds following the prescribed turns into the target. -/
private noncomputable def good : List Letter → Set ℂ
  | [] => closedBall 0 (1 / 2)
  | l :: w => closedBall l.center R ∩ l.glob 5 ⁻¹' good w

private theorem good_convex (w : List Letter) : Convex ℝ (good w) := by
  induction w with
  | nil => exact convex_closedBall _ _
  | cons l w ih =>
    rw [good]
    apply (convex_closedBall _ _).inter
    intro x hx y hy a b ha hb hab
    change l.glob 5 _ ∈ good w
    have he : l.glob 5 (a • x + b • y) = a • l.glob 5 x + b • l.glob 5 y := by
      rw [eq_sub_of_add_eq hab]
      simp only [real_smul, Letter.glob]
      push_cast
      ring
    rw [he]
    exact ih hx hy ha hb hab

private theorem good_target {w : List Letter} {x : ℂ} (hx : x ∈ good w) :
    ‖applyWord 5 R w x‖ ≤ 1 / 2 := by
  induction w generalizing x with
  | nil => simpa [good, applyWord, mem_closedBall] using hx
  | cons l w ih =>
    rw [good] at hx
    rw [applyWord, Letter.perm_apply_of_mem hx.1]
    exact ih hx.2

/-- A numerator for the corner, whose value is `ζ - ζ² + ζ³ - ζ⁴`. -/
private def tip : Cyc := ⟨1, 2, 0, 2⟩

private theorem embed_tip : tip.embed = necklacePoint 5 := by
  let a := π / 5
  have hc : (Real.cos a : ℂ) ≠ 0 := by
    apply ofReal_ne_zero.mpr
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by unfold a; linarith [Real.pi_pos], by unfold a; linarith [Real.pi_pos]⟩).ne'
  have he : zeta * exp (((-a : ℝ) : ℂ) * I) = exp (a * I) := by
    rw [zeta, ← exp_add]
    congr 1
    unfold a
    push_cast
    ring
  have he' : zeta * (1 - necklacePoint 5) = 1 + necklacePoint 5 := by
    rw [exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, ofReal_neg] at he
    rw [necklacePoint, Nat.cast_ofNat, Real.tan_eq_sin_div_cos]
    change zeta * (1 - ((Real.sin a / Real.cos a : ℝ) : ℂ) * I) =
      1 + ((Real.sin a / Real.cos a : ℝ) : ℂ) * I
    rw [ofReal_div]
    field_simp
    linear_combination he
  have hn : zeta + 1 ≠ 0 := by
    intro h
    have h' := zeta_pow_five
    rw [eq_neg_of_add_eq_zero_left h] at h'
    norm_num at h'
  norm_num [tip, embed]
  apply mul_left_cancel₀ hn
  linear_combination 2 * one_add_zeta_add + he'

private noncomputable def point (v : Cyc) : ℂ := v.embed / 2

/-- Rotate the numerator around the doubled centre. -/
private def turn (l : Letter) (v : Cyc) : Cyc :=
  pentagon.step l (v - center l) + center l

private theorem point_turn (l : Letter) (v : Cyc) :
    point (turn l v) = l.glob 5 (point v) := by
  simp only [point, turn, embed_add, pentagon_isSound.embed_step, embed_sub,
    embed_center, Letter.glob]
  ring

/-- The doubled disk has squared radius `80 - 32φ` and the doubled target radius is one. -/
private def check : List Letter → Cyc → Bool
  | [], v => memCheckAt 1 0 ⟨0, 0, 0, 0⟩ v
  | l :: w, v => memCheckAt 80 (-32) (center l + center l) v && check w (turn l v)

private theorem twice_radius : √((80 : ℤ) + (-32 : ℤ) * φ) ≤ 2 * R := by
  rw [necklaceRadius_five, Real.goldenRatio]
  push_cast
  rw [show 80 + -32 * ((1 + √5) / 2) = 4 ^ 2 * (4 - √5) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact le_of_eq (by ring)

private theorem good_of_check {w : List Letter} {v : Cyc} (h : check w v = true) :
    point v ∈ good w := by
  induction w generalizing v with
  | nil =>
    rw [check] at h
    have hm := mem_closedBall_of_memCheckAt h (r := 1) (by norm_num)
    simp only [embed, Int.cast_zero, zero_mul, add_zero, mem_closedBall, dist_zero_right] at hm
    rw [good, mem_closedBall, dist_zero_right, point, Complex.norm_div, Complex.norm_two]
    exact div_le_div_of_nonneg_right hm (by norm_num)
  | cons l w ih =>
    rw [check, Bool.and_eq_true] at h
    rw [good, mem_inter_iff, mem_preimage, ← point_turn]
    refine ⟨?_, ih h.2⟩
    have hm := mem_closedBall_of_memCheckAt h.1 twice_radius
    rw [mem_closedBall, dist_eq_norm, embed_add, embed_center] at hm
    rw [mem_closedBall, dist_eq_norm, point,
      show v.embed / 2 - l.center = (v.embed - (l.center + l.center)) / 2 by ring,
      Complex.norm_div, Complex.norm_two]
    linarith

private theorem cover {w : List Letter} {x y z : Cyc} {p : ℂ}
    (h : check w x && check w y && check w z = true)
    (hp : p ∈ convexHull ℝ ({point x, point y, point z} : Set ℂ)) :
    ∃ z ∈ orbit 5 5 R R p, ‖z‖ ≤ 1 / 2 := by
  simp only [Bool.and_eq_true] at h
  refine ⟨_, applyWord_mem_orbit w (mem_orbit_self 5 5 R R p), good_target ?_⟩
  refine convexHull_min ?_ (good_convex w) hp
  rintro _ (rfl | rfl | rfl)
  · exact good_of_check h.1.1
  · exact good_of_check h.1.2
  · exact good_of_check h.2

private def origin : Cyc := ⟨0, 0, 0, 0⟩

private theorem vertices :
    point (left + left) = -1 ∧ point origin = 0 ∧ point (tip + tip) = necklacePoint 5 ∧
    point left = midpoint ℝ (-1 : ℂ) 0 ∧ point tip = midpoint ℝ 0 (necklacePoint 5) ∧
    point (left + tip) = midpoint ℝ (-1 : ℂ) (necklacePoint 5) := by
  have hl : left.embed = -1 := by norm_num [left, embed]
  have ho : origin.embed = 0 := by norm_num [origin, embed]
  simp only [point, embed_add, embed_tip, hl, ho, midpoint_eq_smul_add, invOf_eq_inv,
    real_smul]
  push_cast
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end FiveCover

open FiveCover Letter

/-- Every point in the fundamental triangle reaches the target at the necklace radius. -/
theorem five_cover {p : ℂ} (hp : p ∈ convexHull ℝ ({-1, 0, necklacePoint 5} : Set ℂ)) :
    ∃ z ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) p, ‖z‖ ≤ 1 / 2 := by
  obtain ⟨hx, hy, hz, hxy, hyz, hxz⟩ := vertices
  rcases mem_midpoint_triangle hp with h | h | h | h
  · rw [← hxy, ← hxz, ← hx] at h
    exact cover (w := [bInv, aInv, bInv, a, b, a]) (by decide) h
  · rw [← hxy, ← hyz, ← hy] at h
    exact cover (w := []) (by decide) h
  · rw [← hxz, ← hyz, ← hz] at h
    exact cover (w := [b, a, b, aInv, bInv, aInv, bInv]) (by decide) h
  · rw [← hxy, ← hxz, ← hyz] at h
    exact cover (w := [bInv, aInv, bInv]) (by decide) h

end TDCSG.Supercritical

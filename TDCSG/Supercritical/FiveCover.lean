/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Necklace
import TDCSG.CriticalRadius.Five.Cyclotomic
import TDCSG.Supercritical.Midpoints
import Mathlib.Tactic.Module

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
private noncomputable def good (r : ℝ) : List Letter → Set ℂ
  | [] => closedBall 0 (1 / 2)
  | l :: w => closedBall l.center r ∩ l.glob 5 ⁻¹' good r w

private theorem good_mix {x y : ℂ} {a b r s : ℝ} {w : List Letter}
    (hx : x ∈ good r w) (hy : y ∈ good s w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ good (a * r + b * s) w := by
  induction w generalizing x y with
  | nil =>
    rw [good] at hx hy ⊢
    exact convex_closedBall _ _ hx hy ha hb hab
  | cons l w ih =>
    rw [good] at hx hy ⊢
    constructor
    · have h := norm_add_le (a • (x - l.center)) (b • (y - l.center))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
      rw [mem_closedBall, dist_eq_norm, show a • x + b • y - l.center =
          a • (x - l.center) + b • (y - l.center) by rw [eq_sub_of_add_eq hab]; module]
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact hx.1) ha) (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact hy.1) hb))
    · change l.glob 5 _ ∈ good _ w
      have he : l.glob 5 (a • x + b • y) = a • l.glob 5 x + b • l.glob 5 y := by
        rw [eq_sub_of_add_eq hab]
        simp only [real_smul, Letter.glob]
        push_cast
        ring
      rw [he]
      exact ih hx.2 hy.2

/-- Radius bounds interpolate with the seeds. Only the upper corner may need equality. -/
private def certified (w : List Letter) : Set ℂ :=
  {x | ∃ r ≤ R, x ∈ good r w ∧ (r = R → x = necklacePoint 5)}

private theorem certified_convex (w : List Letter) : Convex ℝ (certified w) := by
  rintro x ⟨r, hr, hx, ex⟩ y ⟨s, hs, hy, ey⟩ a b ha hb hab
  rcases ha.eq_or_lt with h | ha
  · simpa [← h, show b = 1 by linarith] using (show y ∈ certified w from ⟨s, hs, hy, ey⟩)
  rcases hb.eq_or_lt with h | hb
  · simpa [← h, show a = 1 by linarith] using (show x ∈ certified w from ⟨r, hr, hx, ex⟩)
  have he : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
  refine ⟨_, (add_le_add (mul_le_mul_of_nonneg_left hr ha.le)
    (mul_le_mul_of_nonneg_left hs hb.le)).trans_eq he, good_mix hx hy ha.le hb.le hab, ?_⟩
  intro h
  have er : r = R := hr.eq_of_not_lt fun hlt ↦ by nlinarith
  have es : s = R := hs.eq_of_not_lt fun hlt ↦ by nlinarith
  rw [ex er, ey es, ← add_smul, hab, one_smul]

private theorem good_target {r : ℝ} {w : List Letter} {x : ℂ} (hx : x ∈ good r w) :
    ‖applyWord 5 r w x‖ ≤ 1 / 2 := by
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
private def check (m : ℤ) : List Letter → Cyc → Bool
  | [], v => memCheckAt 1 0 ⟨0, 0, 0, 0⟩ v
  | l :: w, v => memCheckAt m (-32) (center l + center l) v && check m w (turn l v)

private theorem twice_radius : √((80 : ℤ) + (-32 : ℤ) * φ) = 2 * R := by
  rw [necklaceRadius_five, Real.goldenRatio]
  push_cast
  rw [show 80 + -32 * ((1 + √5) / 2) = 4 ^ 2 * (4 - √5) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private theorem good_of_check {m : ℤ} {r : ℝ} {w : List Letter} {v : Cyc}
    (h : check m w v = true) (hr : √(m + (-32 : ℤ) * φ) ≤ 2 * r) :
    point v ∈ good r w := by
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
    have hm := mem_closedBall_of_memCheckAt h.1 hr
    rw [mem_closedBall, dist_eq_norm, embed_add, embed_center] at hm
    rw [mem_closedBall, dist_eq_norm, point,
      show v.embed / 2 - l.center = (v.embed - (l.center + l.center)) / 2 by ring,
      Complex.norm_div, Complex.norm_two]
    linarith

private theorem strict_check {w : List Letter} {v : Cyc} (h : check 79 w v = true) :
    ∃ r < R, point v ∈ good r w := by
  let r : ℝ := √((79 : ℤ) + (-32 : ℤ) * φ) / 2
  have hlt : r < R := by
    rw [show R = √((80 : ℤ) + (-32 : ℤ) * φ) / 2 by rw [twice_radius]; ring]
    apply div_lt_div_of_pos_right _ (by norm_num)
    apply Real.sqrt_lt_sqrt
    · rw [Real.goldenRatio]
      push_cast
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    · push_cast; linarith
  exact ⟨r, hlt, good_of_check h (by unfold r; linarith)⟩

private theorem strict_vertex {w : List Letter} {v : Cyc} (h : check 79 w v = true) :
    point v ∈ certified w := by
  obtain ⟨r, hr, h⟩ := strict_check h
  exact ⟨r, hr.le, h, fun he ↦ (hr.ne he).elim⟩

private theorem cover {w : List Letter} {x y z : Cyc} {p : ℂ}
    (hx : check 79 w x = true) (hy : check 79 w y = true) (hz : point z ∈ certified w)
    (hp : p ∈ convexHull ℝ ({point x, point y, point z} : Set ℂ)) :
    ∃ r ≤ R, (r = R → p = necklacePoint 5) ∧ ∃ z ∈ orbit 5 5 r r p, ‖z‖ ≤ 1 / 2 := by
  have hs : ({point x, point y, point z} : Set ℂ) ⊆ certified w := by
    rintro _ (rfl | rfl | rfl)
    exacts [strict_vertex hx, strict_vertex hy, hz]
  obtain ⟨r, hr, h, he⟩ := convexHull_min hs (certified_convex w) hp
  exact ⟨r, hr, he, _, applyWord_mem_orbit w (mem_orbit_self 5 5 r r p), good_target h⟩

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

/-- The corner word begins with a right turn followed by a legal left turn.
All the remaining turns fit in a strictly smaller disk. -/
theorem five_cover_exit :
    b.glob 5 (necklacePoint 5) ∈ closedBall a.center (necklaceRadius 5) ∧
    ∃ r < necklaceRadius 5, ∃ z ∈ orbit 5 5 r r (a.glob 5 (b.glob 5 (necklacePoint 5))),
      ‖z‖ ≤ 1 / 2 := by
  rw [← vertices.2.2.1, ← point_turn, ← point_turn]
  have h := good_of_check (v := turn b (tip + tip)) (w := [a, b, aInv, bInv, aInv, bInv])
    (by decide) twice_radius.le
  obtain ⟨r, hr, h'⟩ := strict_check (v := turn a (turn b (tip + tip)))
    (w := [b, aInv, bInv, aInv, bInv]) (by decide)
  rw [good] at h
  exact ⟨h.1, r, hr, _, applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _), good_target h'⟩

/-- Every seed in the triangle reaches the half-unit ball. Only the upper corner can
require the full necklace radius. -/
theorem five_cover_radius {p : ℂ}
    (hp : p ∈ convexHull ℝ ({-1, 0, necklacePoint 5} : Set ℂ)) :
    ∃ r ≤ necklaceRadius 5, (r = necklaceRadius 5 → p = necklacePoint 5) ∧
      ∃ z ∈ orbit 5 5 r r p, ‖z‖ ≤ 1 / 2 := by
  obtain ⟨hx, hy, hz, hxy, hyz, hxz⟩ := vertices
  rcases mem_midpoint_triangle hp with h | h | h | h
  · rw [← hxy, ← hxz, ← hx] at h
    exact cover (w := [bInv, aInv, bInv, a, b, a])
      (by decide) (by decide) (strict_vertex (by decide)) h
  · rw [← hxy, ← hyz, ← hy] at h
    exact cover (w := [])
      (by decide) (by decide) (strict_vertex (by decide)) h
  · rw [← hxz, ← hyz, ← hz] at h
    exact cover (w := [b, a, b, aInv, bInv, aInv, bInv])
      (by decide) (by decide) ⟨_, le_rfl, good_of_check (by decide) twice_radius.le, fun _ ↦ hz⟩ h
  · rw [← hxy, ← hxz, ← hyz] at h
    exact cover (w := [bInv, aInv, bInv])
      (by decide) (by decide) (strict_vertex (by decide)) h

/-- Every point in the fundamental triangle reaches the target at the necklace radius. -/
theorem five_cover {p : ℂ} (hp : p ∈ convexHull ℝ ({-1, 0, necklacePoint 5} : Set ℂ)) :
    ∃ z ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) p, ‖z‖ ≤ 1 / 2 := by
  obtain ⟨r, hr, _, z, hz, h⟩ := five_cover_radius hp
  exact ⟨z, orbit_mono 5 5 hr hr p hz, h⟩

end TDCSG.Supercritical

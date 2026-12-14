/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.OverlapSector
public import TDCSG.CriticalRadius.Twelve
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Quadratic vertex certificates at order twelve

The existing cyclotomic model encodes the vertices with denominator ten. The
model computes turns and compares their squared distances to the prescribed
radii in the real quadratic field.
-/

/-
Main statement: if the exact order-twelve certificate accepts a vertex, the
vertex belongs to the convex set of points routed by the word to the indicated
target ball, with the first disk test supplied separately by overlap membership.
-/

@[expose] public section

open Complex Metric Set TDCSG.CycQ
open scoped Real

namespace TDCSG.Supercritical.TwelveCover

/-- The candidate order-twelve overlap threshold. -/
noncomputable def radius : ℝ := √(44 - 24 * √3)

/-- The closed target balls fit in this margin around each symmetric seed. -/
theorem seed_radius_add_margin_le : √(40 - 22 * √3) + 179 / 1000 ≤ radius := by
  obtain ⟨hl, hu⟩ := Twelve.sqrt_three_bounds
  have h₁ : √(40 - 22 * √3) < 1.378 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have h₂ : 1.558 < radius := Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

theorem radius_sq : radius ^ 2 = 44 - 24 * √3 := by
  rw [radius, Real.sq_sqrt]
  linarith [Twelve.sqrt_three_bounds.2]

theorem one_le_radius : 1 ≤ radius := by
  have hr : 0 ≤ radius := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (by norm_num) hr).mp
  rw [radius_sq]
  linarith [Twelve.sqrt_three_bounds.2]

/-- A numerator with real and imaginary coordinates in the real quadratic field. -/
def coords (x y : Quad 3) : CycQ 3 :=
  ofQuad x + mulZeta (mulZeta (mulZeta (ofQuad y)))

/-- The point represented by a numerator with denominator d. -/
noncomputable def point (d : ℕ) (x : CycQ 3) : ℂ := embed Twelve.zeta x / d

theorem point_coords (d : ℕ) (x y : Quad 3) :
    point d (coords x y) = ⟨x.toReal / d, y.toReal / d⟩ := by
  have h (z : ℝ) : (z : ℂ) / d = ((z / d : ℝ) : ℂ) := by push_cast; rfl
  rw [point, coords, embed_add, embed_ofQuad Twelve.isRoot_zeta]
  simp only [embed_mulZeta Twelve.isRoot_zeta, embed_ofQuad Twelve.isRoot_zeta]
  rw [show Twelve.zeta * (Twelve.zeta * (Twelve.zeta * (y.toReal : ℂ))) =
      Twelve.zeta ^ 3 * (y.toReal : ℂ) by ring, Twelve.zeta_cube, mul_comm I,
    add_div, mul_div_right_comm, h, h]
  apply Complex.ext <;> simp

theorem point_midpoint (x y : CycQ 3) :
    point 10 (x + y) = midpoint ℝ (point 5 x) (point 5 y) := by
  simp [point, midpoint_eq_smul_add, real_smul]
  ring

theorem point_double (x : CycQ 3) : point 10 (x + x) = point 5 x := by
  rw [point_midpoint, midpoint_self]

/-- The fixed centre of a letter at denominator ten. -/
def centerNumerator (l : Letter) : CycQ 3 := CycQ.smul 5 (CycQ.center l)

private theorem point_center (l : Letter) : point 10 (centerNumerator l) = l.center := by
  simp [point, centerNumerator, embed_center]
  ring

/-- Apply a turn to the numerator of a point with denominator ten. -/
def turn (l : Letter) (x : CycQ 3) : CycQ 3 :=
  centerNumerator l + rot l (x - centerNumerator l)

private theorem point_turn (l : Letter) (x : CycQ 3) :
    point 10 (turn l x) = l.glob 12 (point 10 x) := by
  rw [Letter.glob, ← point_center l]
  simp only [point, turn, embed_add, embed_sub, embed_rot Twelve.isRoot_zeta]
  ring

/-- The test for a single vertex, including all disk tests and the final ball. -/
def checkWord (target : CycQ 3) : List Letter → CycQ 3 → Bool
  | [], x => memOK ⟨179 ^ 2, 0⟩ 0 (CycQ.smul 200 target) (CycQ.smul 200 x) (ofInt 0)
  | l :: w, x => memOK ⟨1100, -600⟩ 0 (centerNumerator l) x (ofInt 0) &&
      checkWord target w (turn l x)

/-- The certificate uses overlap membership for the first step. -/
def check (target : CycQ 3) : List Letter → CycQ 3 → Bool
  | [], x => checkWord target [] x
  | l :: w, x => checkWord target w (turn l x)

private theorem mem_ball_of_scaled_check {k : ℤ} {x y : CycQ 3} {r : ℝ} {q : Quad 3}
    (hk : 0 < (k : ℝ)) (hr : √q.toReal ≤ 5 * k * r)
    (h : memOK q 0 (CycQ.smul k y) (CycQ.smul k x) (ofInt 0) = true) :
    point 10 x ∈ closedBall (point 10 y) r := by
  have hm := mem_of_memOK Twelve.isRoot_zeta h (by simp) hr
  rw [mem_closedBall, pt, embed_smul, embed_smul, embed_ofInt] at hm
  have he (z : CycQ 3) : (k : ℂ) * embed Twelve.zeta z / 2 = (5 * k : ℂ) * point 10 z := by
    simp [point]
    ring
  norm_num at hm
  rw [he, he, dist_eq_norm, ← mul_sub, norm_mul,
    show (5 * (k : ℂ)) = ((5 * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
    norm_real, Real.norm_of_nonneg (by positivity)] at hm
  rw [mem_closedBall, dist_eq_norm]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 5 * (k : ℝ))).mp hm

private theorem wordTarget_of_checkWord {w : List Letter} {x target : CycQ 3}
    (h : checkWord target w x = true) :
    point 10 x ∈ wordTarget 12 radius (closedBall (point 10 target) (179 / 1000)) w := by
  induction w generalizing x with
  | nil =>
    exact mem_ball_of_scaled_check (r := 179 / 1000) (by norm_num)
      (by
        norm_num [Quad.toReal]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) h
  | cons l w ih =>
    rw [checkWord, Bool.and_eq_true] at h
    rw [wordTarget, mem_inter_iff, mem_preimage, ← point_turn]
    refine ⟨?_, ih h.2⟩
    rw [← point_center l]
    have hk : 0 < ((1 : ℤ) : ℝ) := by norm_num
    have hone (v : CycQ 3) : CycQ.smul 1 v = v := by cases v; simp [CycQ.smul]
    apply mem_ball_of_scaled_check hk _ (by simpa only [hone] using h.1)
    norm_num [Quad.toReal]
    rw [show 1100 + -(600 * √3) = 25 * (44 - 24 * √3) by ring, Real.sqrt_mul (by norm_num)]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact le_rfl

/-- An exact vertex certificate gives membership in the word's convex domain
with the first disk test left to overlap membership. -/
theorem overlapWordTarget_of_check {w : List Letter} {x target : CycQ 3}
    (h : check target w x = true) :
    point 10 x ∈ overlapWordTarget 12 radius (closedBall (point 10 target) (179 / 1000)) w := by
  cases w with
  | nil => exact wordTarget_of_checkWord h
  | cons l w =>
    rw [overlapWordTarget, mem_preimage, ← point_turn]
    exact wordTarget_of_checkWord h

/-- The three vertex certificates route an overlap point in their convex hull into
the prescribed ball. -/
theorem orbit_meets_ball_of_check {p : ℂ} {w : List Letter} {x y z target : CycQ 3}
    (hp : p ∈ overlap radius)
    (ht : p ∈ convexHull ℝ ({point 10 x, point 10 y, point 10 z} : Set ℂ))
    (hx : check target w x = true) (hy : check target w y = true) (hz : check target w z = true) :
    ∃ q ∈ orbit 12 12 radius radius p, q ∈ closedBall (point 10 target) (179 / 1000) := by
  apply orbit_meets_of_mem_overlapWordTarget hp (w := w)
  refine (convexHull_min ?_ (convex_overlapWordTarget (convex_closedBall _ _) w)) ht
  intro t h
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  exacts [overlapWordTarget_of_check hx, overlapWordTarget_of_check hy,
    overlapWordTarget_of_check hz]

end TDCSG.Supercritical.TwelveCover

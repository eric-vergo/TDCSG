/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.TenCoverChord
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Exact arithmetic for the tenfold overlap cover

Represent each vertex by a cyclotomic integer divided by 100. In rotated
coordinates the two tests for a target rectangle become disk tests on the
sum and difference of that integer and its conjugate.
-/

@[expose] public section

open Complex Metric Set TDCSG.Five TDCSG.Five.Cyc TDCSG.Suspension
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Supercritical.TenCover

/-- The point represented by a numerator with denominator d. -/
noncomputable def point (d : ℕ) (x : Cyc) : ℂ := embed x / d

theorem point_midpoint (x y : Cyc) :
    point 100 (x + y) = midpoint ℝ (point 50 x) (point 50 y) := by
  simp [point, midpoint_eq_smul_add, real_smul]
  ring

theorem point_double (x : Cyc) : point 100 (x + x) = point 50 x := by
  rw [point_midpoint, midpoint_self]

/-- Numerator of the centre of a turn. -/
def centerNumerator (l : Letter) : Cyc := (100 : ℤ) • center l

private theorem point_center (l : Letter) : point 100 (centerNumerator l) = l.center := by
  simp [point, centerNumerator, embed_center]

/-- Apply a global turn to the numerator of a point. -/
def turn (l : Letter) (x : Cyc) : Cyc :=
  let v := x - centerNumerator l
  centerNumerator l + match l with
    | .a | .b => Ten.model.rot v
    | .aInv | .bInv => Ten.model.rotInv v

private theorem point_turn (l : Letter) (x : Cyc) :
    point 100 (turn l x) = l.glob 10 (point 100 x) := by
  rw [Letter.glob, ← point_center l]
  cases l <;> simp only [point, turn, embed_add, embed_sub, Ten.model_isSound.embed_rot,
    Ten.model_isSound.embed_rotInv, Letter.factor] <;> ring

private theorem disk_of_check {x : Cyc} {l : Letter}
    (h : memCheckAt 480000 (-280000) (centerNumerator l) x = true) :
    point 100 x ∈ closedBall l.center radius := by
  have hr : √(((480000 : ℤ) : ℝ) + ((-280000 : ℤ) : ℝ) * φ) ≤ 100 * radius := by
    norm_num [Real.goldenRatio]
    rw [show 480000 + -(280000 * ((1 + √5) / 2)) = 100 ^ 2 * (34 - 14 * √5) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact le_rfl
  have hm := mem_closedBall_of_memCheckAt h hr
  rw [mem_closedBall, dist_eq_norm] at hm
  rw [← point_center l, mem_closedBall, dist_eq_norm, point, point, ← sub_div, norm_div]
  norm_num
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr (by linarith)

def origin : Cyc := ⟨0, 0, 0, 0⟩

/-- For the rotated numerator v, the norms of v + conj v and v - conj v
are 200 times the absolute values of the two coordinates. -/
def checkTarget (d x : Cyc) : Bool :=
  let v := mul x (Cyc.conj d)
  memCheckAt (447 ^ 2) 0 origin (v + Cyc.conj v) &&
    memCheckAt (19 ^ 2) 0 origin (v - Cyc.conj v)

private theorem norm_of_check {x : Cyc} {k : ℤ} (hk : 0 ≤ k)
    (h : memCheckAt (k ^ 2) 0 origin x = true) : ‖embed x‖ ≤ k := by
  have hm := mem_closedBall_of_memCheckAt (r := k) h
    (by simp [Real.sqrt_sq (show (0 : ℝ) ≤ k by exact_mod_cast hk)])
  have ho : embed origin = 0 := by simp [origin, embed]
  simpa only [ho, mem_closedBall, dist_zero_right] using hm

private theorem mem_target_of_check {d x : Cyc} (h : checkTarget d x = true) :
    point 100 x ∈ target (embed d) := by
  let z := point 100 x * (starRingEnd ℂ) (embed d)
  have he : embed (mul x (Cyc.conj d)) = 100 * z := by
    simp [z, point, embed_mul, embed_conj]
    ring
  rw [checkTarget, Bool.and_eq_true] at h
  have hr := norm_of_check (by norm_num) h.1
  have hi := norm_of_check (by norm_num) h.2
  rw [embed_add, embed_conj, he, Complex.add_conj] at hr
  rw [embed_sub, embed_conj, he, Complex.sub_conj] at hi
  norm_num [norm_real, Real.norm_eq_abs, abs_mul, mul_re, mul_im] at hr hi
  change |z.re| ≤ 447 / 200 ∧ |z.im| ≤ 19 / 200
  constructor <;> linarith

/-- Check all turns at the contact radius, then test the final rectangle. -/
def checkWord (d : Cyc) : List Letter → Cyc → Bool
  | [], x => checkTarget d x
  | l :: w, x => memCheckAt 480000 (-280000) (centerNumerator l) x &&
      checkWord d w (turn l x)

/-- The initial turn uses the starting point's overlap membership. -/
def check (d : Cyc) : List Letter → Cyc → Bool
  | [], x => checkTarget d x
  | l :: w, x => checkWord d w (turn l x)

private theorem wordTarget_of_checkWord {w : List Letter} {x d : Cyc}
    (h : checkWord d w x = true) :
    point 100 x ∈ wordTarget 10 radius (target (embed d)) w := by
  induction w generalizing x with
  | nil => exact mem_target_of_check h
  | cons l w ih =>
    rw [checkWord, Bool.and_eq_true] at h
    rw [wordTarget, mem_inter_iff, mem_preimage, ← point_turn]
    exact ⟨disk_of_check h.1, ih h.2⟩

theorem overlapWordTarget_of_check {w : List Letter} {x d : Cyc}
    (h : check d w x = true) :
    point 100 x ∈ overlapWordTarget 10 radius (target (embed d)) w := by
  cases w with
  | nil => exact mem_target_of_check h
  | cons l w =>
    rw [overlapWordTarget, mem_preimage, ← point_turn]
    exact wordTarget_of_checkWord h

/-- Three vertex certificates suffice for the entire triangle intersected
with the overlap, even when a vertex itself fails the initial turn. -/
theorem infinite_of_checked_triangle {p : ℂ} {w : List Letter} {x y z d : Cyc}
    (hp : p ∈ overlap radius) (hd : d = Ten.dirU ∨ d = Cyc.conj Ten.dirU)
    (ht : p ∈ convexHull ℝ ({point 100 x, point 100 y, point 100 z} : Set ℂ))
    (hx : check d w x = true) (hy : check d w y = true) (hz : check d w z = true) :
    (orbit 10 10 radius radius p).Infinite := by
  have ht' : p ∈ overlapWordTarget 10 radius (target (embed d)) w := by
    refine (convexHull_min ?_ (convex_overlapWordTarget (convex_target _) w)) ht
    intro t h
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    exacts [overlapWordTarget_of_check hx, overlapWordTarget_of_check hy,
      overlapWordTarget_of_check hz]
  obtain ⟨q, hq, htarget⟩ := orbit_meets_of_mem_overlapWordTarget hp ht'
  rw [← CriticalRadius.orbit_eq_of_mem hq]
  refine infinite_orbit_of_mem_target ?_ htarget
  rcases hd with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (embed_conj _)

end TDCSG.Supercritical.TenCover

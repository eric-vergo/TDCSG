/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.OverlapMono
public import TDCSG.Supercritical.TenCoverArithmetic
import TDCSG.Supercritical.Midpoints

/-!
# A thirteen-triangle cover at order ten

An overlap minimum in the first quadrant lies in a truncated sector. Each
triangle in this sector has a word taking its overlap points into the closed
rectangle around the critical chord or its reflection.
-/

public section

open Complex Metric Set TDCSG.Five TDCSG.Five.Cyc
open scoped Real goldenRatio

namespace TDCSG.Supercritical

namespace TenCover

local notation "s" => Real.sin (π / 5)
local notation "τ" => (s * (5 - √5) / 5)

private theorem sin_pos : 0 < s :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem factor_eq : Letter.factor 10 .bInv = ⟨(1 + √5) / 4, s⟩ := by
  rw [Letter.factor, Nat.cast_ofNat, show 2 * π * I / 10 = ((π / 5 : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.ext (by rw [exp_ofReal_mul_I_re, Real.cos_pi_div_five])
    (by rw [exp_ofReal_mul_I_im])

private theorem slope_eq : s * τ = 1 - (1 + √5) / 4 := by
  have h := Real.sin_sq_add_cos_sq (π / 5)
  rw [Real.cos_pi_div_five] at h
  have h₅ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs : s ^ 2 = (5 - √5) / 8 := by nlinarith only [h, h₅]
  linear_combination (5 - √5) / 5 * hs + h₅ / 40

private def vertical : Cyc := linePt (Ten.dirU - Cyc.conj Ten.dirU) 3 (-1)

private theorem embed_vertical : embed vertical = ((5 * τ : ℝ) : ℂ) * I := by
  have h : (embed Ten.dirU).im = s := by
    have he : Letter.factor 10 .bInv = -(starRingEnd ℂ) (embed Ten.dirU) := by
      rw [Letter.factor, Nat.cast_ofNat, Ten.exp_two_pi_I_div_ten, Ten.embed_dirU,
        Five.conj_zeta_sq]
    have hi := congrArg Complex.im (he.symm.trans factor_eq)
    simpa using hi
  rw [vertical, embed_linePt, embed_sub, embed_conj, Complex.sub_conj, h, Real.goldenRatio]
  push_cast
  ring

private def vertexA : Cyc := ⟨0, 0, 0, 0⟩
private def vertexB : Cyc := linePt Cyc.right (-150) 100
private def vertexC : Cyc := (35 : ℤ) • Cyc.right
private def vertexD : Cyc := vertexC + (3 : ℤ) • vertical
private def vertexE : Cyc := (10 : ℤ) • vertical
private def vertexF : Cyc := vertexB + linePt vertical 40 (-20)

private theorem embed_right : embed Cyc.right = 1 := by simp [Cyc.right, embed]

private theorem point_A : point 50 vertexA = ⟨0, 0⟩ := by
  apply Complex.ext <;> simp [vertexA, point, embed]

private theorem point_B : point 50 vertexB = ⟨√5 - 2, 0⟩ := by
  apply Complex.ext <;>
    norm_num [vertexB, point, embed_linePt, embed_right, Real.goldenRatio, div_re, div_im,
      normSq_apply]
  ring

private theorem point_C : point 50 vertexC = ⟨7 / 10, 0⟩ := by
  apply Complex.ext <;> norm_num [vertexC, point, embed_right, div_re, div_im, normSq_apply]

private theorem point_D : point 50 vertexD = ⟨7 / 10, (1 - 7 / 10) * τ⟩ := by
  apply Complex.ext <;>
    norm_num [-Complex.ofReal_sin, vertexD, vertexC, point, embed_right, embed_vertical, div_re,
      div_im, normSq_apply, mul_re, mul_im]
  ring

private theorem point_E : point 50 vertexE = ⟨0, τ⟩ := by
  apply Complex.ext <;>
    norm_num [-Complex.ofReal_sin, vertexE, point, embed_vertical, div_re, div_im,
      normSq_apply, mul_re, mul_im]
  ring

private theorem point_F : point 50 vertexF = ⟨√5 - 2, (1 - (√5 - 2)) * τ⟩ := by
  apply Complex.ext <;>
    norm_num [-Complex.ofReal_sin, vertexF, vertexB, point, embed_linePt, embed_right,
      embed_vertical, Real.goldenRatio, div_re, div_im, normSq_apply, mul_re, mul_im] <;> ring

private theorem mem_coarse_triangles {p : ℂ} (hx₀ : 0 ≤ p.re) (hxw : p.re ≤ 7 / 10)
    (hy₀ : 0 ≤ p.im) (hyt : p.im ≤ (1 - p.re) * τ) :
    let A := point 50 vertexA
    let B := point 50 vertexB
    let C := point 50 vertexC
    let D := point 50 vertexD
    let E := point 50 vertexE
    let F := point 50 vertexF
    p ∈ convexHull ℝ ({A, B, E} : Set ℂ) ∨ p ∈ convexHull ℝ ({B, E, F} : Set ℂ) ∨
    p ∈ convexHull ℝ ({B, C, D} : Set ℂ) ∨ p ∈ convexHull ℝ ({B, D, F} : Set ℂ) := by
  obtain ⟨hl, hu⟩ := sqrt_five_bounds
  simpa only [point_A, point_B, point_C, point_D, point_E, point_F] using
    mem_overlap_sector_triangles (b := √5 - 2) (w := 7 / 10) (t := τ)
      (by linarith) (by linarith) (by norm_num)
      (div_pos (mul_pos sin_pos (by linarith)) (by norm_num)) hx₀ hxw hy₀ hyt

open Letter

private def word1 : List Letter :=
  [aInv, bInv, bInv, aInv, b]
private def word2 : List Letter :=
  [a, b, aInv, bInv, bInv, aInv, aInv, bInv, a, b, aInv, bInv, a]
private def word3 : List Letter :=
  [b, a, a, b, b, a, bInv, aInv, aInv, bInv, a]
private def word4 : List Letter :=
  [a, b, b, a, a, b, aInv]
private def word5 : List Letter :=
  [a, b, b, a, bInv, aInv, aInv, bInv, bInv, aInv, b, a, a, b, aInv]
private def word6 : List Letter :=
  [bInv, a, b, b, a, bInv, aInv, b, a, a, b, b, a, bInv, aInv, aInv, bInv, a]
private def word7 : List Letter :=
  [aInv, bInv, a]
private def word8 : List Letter :=
  [a, b, aInv, bInv, bInv, aInv, b, aInv, bInv, bInv, aInv, aInv, bInv, bInv, aInv, b, aInv,
    bInv, bInv, aInv, b, a, a, b, aInv]

private theorem coverABE {p : ℂ} (hp : p ∈ overlap radius)
    (h : p ∈ convexHull ℝ ({point 50 vertexA, point 50 vertexB, point 50 vertexE} : Set ℂ)) :
    (orbit 10 10 radius radius p).Infinite := by
  rcases mem_midpoint_triangle h with h | h | h | h
  · exact infinite_of_checked_triangle (w := word1) (d := Cyc.conj Ten.dirU)
      (x := vertexA + vertexA) (y := vertexA + vertexB) (z := vertexA + vertexE)
      hp (Or.inr rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word2) (d := Cyc.conj Ten.dirU)
      (x := vertexA + vertexB) (y := vertexB + vertexB) (z := vertexB + vertexE)
      hp (Or.inr rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word1) (d := Cyc.conj Ten.dirU)
      (x := vertexA + vertexE) (y := vertexB + vertexE) (z := vertexE + vertexE)
      hp (Or.inr rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word1) (d := Cyc.conj Ten.dirU)
      (x := vertexA + vertexB) (y := vertexA + vertexE) (z := vertexB + vertexE)
      hp (Or.inr rfl) (by simpa only [point_midpoint] using h)
      (by decide) (by decide) (by decide)

private theorem coverBEF {p : ℂ} (hp : p ∈ overlap radius)
    (h : p ∈ convexHull ℝ ({point 50 vertexB, point 50 vertexE, point 50 vertexF} : Set ℂ)) :
    (orbit 10 10 radius radius p).Infinite := by
  rcases mem_midpoint_triangle h with h | h | h | h
  · exact infinite_of_checked_triangle (w := word3) (d := Cyc.conj Ten.dirU)
      (x := vertexB + vertexB) (y := vertexB + vertexE) (z := vertexB + vertexF)
      hp (Or.inr rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word4) (d := Ten.dirU)
      (x := vertexB + vertexE) (y := vertexE + vertexE) (z := vertexE + vertexF)
      hp (Or.inl rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word4) (d := Ten.dirU)
      (x := vertexB + vertexF) (y := vertexE + vertexF) (z := vertexF + vertexF)
      hp (Or.inl rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word4) (d := Ten.dirU)
      (x := vertexB + vertexE) (y := vertexB + vertexF) (z := vertexE + vertexF)
      hp (Or.inl rfl) (by simpa only [point_midpoint] using h)
      (by decide) (by decide) (by decide)

private theorem coverBCD {p : ℂ} (hp : p ∈ overlap radius)
    (h : p ∈ convexHull ℝ ({point 50 vertexB, point 50 vertexC, point 50 vertexD} : Set ℂ)) :
    (orbit 10 10 radius radius p).Infinite := by
  exact infinite_of_checked_triangle (w := word5) (d := Ten.dirU)
    (x := vertexB + vertexB) (y := vertexC + vertexC) (z := vertexD + vertexD)
    hp (Or.inl rfl) (by simpa only [point_double] using h)
    (by decide) (by decide) (by decide)

private theorem coverBDF {p : ℂ} (hp : p ∈ overlap radius)
    (h : p ∈ convexHull ℝ ({point 50 vertexB, point 50 vertexD, point 50 vertexF} : Set ℂ)) :
    (orbit 10 10 radius radius p).Infinite := by
  rcases mem_midpoint_triangle h with h | h | h | h
  · exact infinite_of_checked_triangle (w := word6) (d := Cyc.conj Ten.dirU)
      (x := vertexB + vertexB) (y := vertexB + vertexD) (z := vertexB + vertexF)
      hp (Or.inr rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word7) (d := Cyc.conj Ten.dirU)
      (x := vertexB + vertexD) (y := vertexD + vertexD) (z := vertexD + vertexF)
      hp (Or.inr rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word8) (d := Ten.dirU)
      (x := vertexB + vertexF) (y := vertexD + vertexF) (z := vertexF + vertexF)
      hp (Or.inl rfl) (by simpa only [point_double, point_midpoint] using h)
      (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := word7) (d := Cyc.conj Ten.dirU)
      (x := vertexB + vertexD) (y := vertexB + vertexF) (z := vertexD + vertexF)
      hp (Or.inr rfl) (by simpa only [point_midpoint] using h)
      (by decide) (by decide) (by decide)

/-- The thirteen triangles cover all overlap points in the truncated sector. -/
theorem infinite_orbit_of_mem_sector {p : ℂ} (hp : p ∈ overlap radius) (hx₀ : 0 ≤ p.re)
    (hxw : p.re ≤ 7 / 10) (hy₀ : 0 ≤ p.im) (hyt : p.im ≤ (1 - p.re) * τ) :
    (orbit 10 10 radius radius p).Infinite := by
  rcases mem_coarse_triangles hx₀ hxw hy₀ hyt with h | h | h | h
  exacts [coverABE hp h, coverBEF hp h, coverBCD hp h, coverBDF hp h]

private theorem no_finite_minimum {p : ℂ} (hp : p ∈ overlap radius)
    (hf : (orbit 10 10 radius radius p).Finite) : False := by
  obtain ⟨q, hq, hx, hy, hfin, hmin⟩ := exists_quadrant_overlap_minimum (by decide) hp hf
  obtain ⟨hx', hy'⟩ := overlap_minimum_le_sector hq
    (congrArg Complex.re factor_eq) (congrArg Complex.im factor_eq) hmin
  refine infinite_orbit_of_mem_sector hq hx (by linarith [radius_bounds.2]) hy ?_ hfin
  apply (mul_le_mul_iff_right₀ sin_pos).mp
  rw [mul_left_comm, slope_eq, mul_comm (1 - q.re)]
  exact hy'

end TenCover

/-- Every seed of the closed overlap has infinite orbit at the first omitted
switch of the order-ten polygon trap. -/
theorem allInfinite_overlap_ten_at_cover_radius :
    AllInfinite 10 10 √(34 - 14 * √5) (overlap √(34 - 14 * √5)) := by
  refine ⟨⟨0, ?_⟩, fun _ hp hf ↦ TenCover.no_finite_minimum hp hf⟩
  have hr : 1 ≤ √(34 - 14 * √5) := (by norm_num : (1 : ℝ) ≤ 1.64).trans TenCover.radius_bounds.1.le
  simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter, mem_closedBall] using hr

/-- Upper overlap bound furnished by the thirteen-triangle cover. -/
theorem overlapSuperRadius_ten_le : overlapSuperRadius 10 10 ≤ √(34 - 14 * √5) :=
  (allInfinite_overlap_iff (admissible_of_seven_le (by decide) (by decide))).mp
    allInfinite_overlap_ten_at_cover_radius

end TDCSG.Supercritical

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.Basic
public import TDCSG.CriticalRadius.Basic
import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.SeedThreshold
import Mathlib.Analysis.Normed.Module.Convex

/-!
# First-quadrant sector for finite overlap orbits

A finite equal-order orbit meeting the overlap has a symmetric orbit with a norm
minimum in the first quadrant. A counterclockwise turn about the right centre bounds the
ordinate of this minimum. Convex word domains let one route points in the sector
to a neighborhood of a known infinite seed.
-/

/-
Main statements:
* A finite orbit of an overlap point gives a first-quadrant overlap point with
  finite orbit and least norm among its own overlap points.
* If the counterclockwise multiplier is c + s i, then the minimum z satisfies
  z.re ≤ r - 1 and s * z.im ≤ (1 - c) * (1 - z.re).
* For fixed turns the domain with endpoint in a given closed ball is convex.
  The initial turn can be certified directly by membership in the overlap.
* A point at distance at most r - r₀ from a symmetry of an infinite seed at r₀
  has infinite orbit at r.
-/

public section

open Complex Metric Set TDCSG.CriticalRadius.FoldedWalk
open scoped ComplexConjugate

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {p : ℂ}

/-- A finite equal-order orbit meeting the overlap yields a first-quadrant minimum
among the overlap points of a finite orbit. -/
theorem exists_quadrant_overlap_minimum (hn : n ≠ 0) (hp : p ∈ overlap r)
    (hf : (orbit n n r r p).Finite) :
    ∃ z ∈ overlap r, 0 ≤ z.re ∧ 0 ≤ z.im ∧ (orbit n n r r z).Finite ∧
      ∀ q ∈ orbit n n r r z, q ∈ overlap r → ‖z‖ ≤ ‖q‖ := by
  let S := symmetrizedOrbit n r p
  let K := S ∩ overlap r
  have hS : S.Finite := finite_symmetrizedOrbit hn hf
  have hpK : p ∈ K := ⟨mem_iUnion₂.mpr ⟨p, by simp, mem_orbit_self _ _ _ _ _⟩, hp⟩
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image K (‖·‖) (hS.inter_of_left _) ⟨p, hpK⟩
  have hx' : ∃ y ∈ K, 0 ≤ y.re ∧ ‖y‖ = ‖x‖ := by
    rcases le_total 0 x.re with h | h
    · exact ⟨x, hx, h, rfl⟩
    refine ⟨-x, ⟨neg_mem_symmetrizedOrbit hn hx.1, ?_, ?_⟩, neg_nonneg.mpr h, norm_neg _⟩
    · rw [leftDisk, mem_closedBall, leftCenter, dist_neg_neg]
      exact hx.2.2
    · rw [rightDisk, mem_closedBall, show rightCenter = -leftCenter by
        simp [leftCenter, rightCenter], dist_neg_neg]
      exact hx.2.1
  obtain ⟨y, hy, hre, he⟩ := hx'
  have hy' : ∃ z ∈ K, 0 ≤ z.re ∧ 0 ≤ z.im ∧ ‖z‖ = ‖x‖ := by
    rcases le_total 0 y.im with h | h
    · exact ⟨y, hy, hre, h, he⟩
    have hc (c : ℂ) (he : conj c = c) : dist (conj y) c = dist y c := by
      rw [dist_conj_comm, he]
    refine ⟨conj y, ⟨conj_mem_symmetrizedOrbit hn hy.1, ?_, ?_⟩,
      hre, neg_nonneg.mpr h, (norm_conj y).trans he⟩
    · rw [leftDisk, mem_closedBall, hc _ (by simp [leftCenter])]
      exact hy.2.1
    · rw [rightDisk, mem_closedBall, hc _ (by simp [rightCenter])]
      exact hy.2.2
  obtain ⟨z, hz, hz₁, hz₂, hzx⟩ := hy'
  have hsub : orbit n n r r z ⊆ S := by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz.1
    rw [CriticalRadius.orbit_eq_of_mem hza]
    exact fun _ h ↦ mem_iUnion₂.mpr ⟨a, ha, h⟩
  exact ⟨z, hz.2, hz₁, hz₂, hS.subset hsub, fun w hw hw' ↦
    hzx.trans_le (hmin w ⟨hsub hw, hw'⟩)⟩

/-- The left disk bounds the real coordinate, and a right turn bounds the imaginary
coordinate of any norm minimum in the overlap. -/
theorem overlap_minimum_le_sector {c s : ℝ} (hp : p ∈ overlap r)
    (hc : (Letter.factor n .bInv).re = c) (hs : (Letter.factor n .bInv).im = s)
    (hmin : ∀ q ∈ orbit n n r r p, q ∈ overlap r → ‖p‖ ≤ ‖q‖) :
    p.re ≤ r - 1 ∧ s * p.im ≤ (1 - c) * (1 - p.re) := by
  have hr : 0 ≤ r := dist_nonneg.trans hp.2
  refine ⟨?_, ?_⟩
  · have h := re_le_norm (p - leftCenter)
    rw [sub_re, leftCenter, neg_re, one_re, ← dist_eq_norm] at h
    have hleft : dist p (-1 : ℂ) ≤ r := hp.1
    linarith
  let q := Letter.glob n .bInv p
  have hq : q ∈ orbit n n r r p := by
    rw [show q = Letter.perm n r .bInv p from (Letter.perm_apply_of_mem hp.2).symm]
    exact apply_mem_orbit (Letter.perm_mem_GG _ _ _) (mem_orbit_self _ _ _ _ _)
  have hdist : dist q rightCenter = dist p rightCenter := Letter.dist_glob _ _ _
  have hqre : q.re = 1 + c * (p.re - 1) - s * p.im := by
    simp [q, Letter.glob, Letter.center, rightCenter, mul_re, hc, hs]
    ring
  by_contra! h
  have hre : q.re < p.re := by rw [hqre]; linarith
  have hd (z : ℂ) :
      dist z leftCenter ^ 2 = dist z rightCenter ^ 2 + 4 * z.re := by
    simp only [dist_sq_eq_re_im, leftCenter, rightCenter, neg_re, neg_im, one_re, one_im]
    ring
  have hn (z : ℂ) : ‖z‖ ^ 2 = dist z rightCenter ^ 2 + 2 * z.re - 1 := by
    rw [Complex.sq_norm, normSq_apply, dist_sq_eq_re_im]
    simp only [rightCenter, one_re, one_im]
    ring
  have hleft : q ∈ leftDisk r := by
    apply mem_closedBall.mpr
    refine (sq_le_sq₀ dist_nonneg hr).mp ?_
    rw [hd, hdist]
    linarith [hd p, pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hp.1) 2]
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) (hmin q hq ⟨hleft, hdist.trans_le hp.2⟩) 2
  rw [hn p, hn q, hdist] at hnorm
  linarith

/-- Seeds whose prescribed turns are all legal and end in the target set. -/
@[expose]
noncomputable def wordTarget (n : ℕ) (r : ℝ) (target : Set ℂ) : List Letter → Set ℂ
  | [] => target
  | l :: w => closedBall l.center r ∩ l.glob n ⁻¹' wordTarget n r target w

private theorem convex_glob_preimage {S : Set ℂ} (hS : Convex ℝ S) (l : Letter) :
    Convex ℝ (l.glob n ⁻¹' S) := by
  intro x hx y hy a b ha hb hab
  change l.glob n (a • x + b • y) ∈ S
  have he : l.glob n (a • x + b • y) = a • l.glob n x + b • l.glob n y := by
    rw [eq_sub_of_add_eq hab]
    simp only [real_smul, Letter.glob]
    push_cast
    ring
  rw [he]
  exact hS hx hy ha hb hab

/-- A word's legal domain with an endpoint restriction is convex if the target is convex. -/
theorem convex_wordTarget {target : Set ℂ} (ht : Convex ℝ target) (w : List Letter) :
    Convex ℝ (wordTarget n r target w) := by
  induction w with
  | nil => exact ht
  | cons l w ih => exact (convex_closedBall _ _).inter (convex_glob_preimage ih l)

/-- The first turn of a word starting in the overlap needs no separate disk certificate. -/
@[expose]
noncomputable def overlapWordTarget (n : ℕ) (r : ℝ) (target : Set ℂ) :
    List Letter → Set ℂ
  | [] => target
  | l :: w => l.glob n ⁻¹' wordTarget n r target w

/-- The vertex tests may omit the first turn throughout a convex hull. -/
theorem convex_overlapWordTarget {target : Set ℂ} (ht : Convex ℝ target) (w : List Letter) :
    Convex ℝ (overlapWordTarget n r target w) := by
  cases w with
  | nil => exact ht
  | cons l w => exact convex_glob_preimage (convex_wordTarget ht w) l

private theorem applyWord_mem_target {target : Set ℂ} {w : List Letter}
    (h : p ∈ wordTarget n r target w) : applyWord n r w p ∈ target := by
  induction w generalizing p with
  | nil => exact h
  | cons l w ih =>
    rw [wordTarget, mem_inter_iff, mem_preimage] at h
    rw [applyWord, Letter.perm_apply_of_mem h.1]
    exact ih h.2

/-- For an overlap seed the word routes to the indicated target if its remaining disk
tests and endpoint test hold. -/
theorem orbit_meets_of_mem_overlapWordTarget {target : Set ℂ} {w : List Letter}
    (hp : p ∈ overlap r) (h : p ∈ overlapWordTarget n r target w) :
    ∃ z ∈ orbit n n r r p, z ∈ target := by
  refine ⟨applyWord n r w p, applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _), ?_⟩
  cases w with
  | nil => exact h
  | cons l w =>
    have hd : p ∈ closedBall l.center r := by
      cases l
      exacts [hp.1, hp.1, hp.2, hp.2]
    exact applyWord_mem_target (show p ∈ wordTarget n r target (l :: w) from ⟨hd, h⟩)

/-- Every seed within the available radial margin of a symmetry of an infinite seed
also has infinite orbit. -/
theorem infinite_orbit_of_mem_seed_symmetry_ball {s δ : ℝ} {q z : ℂ}
    (hn : n ≠ 0) (hp : (orbit n n s s p).Infinite)
    (hq : q ∈ ({p, -p, conj p, -conj p} : Set ℂ))
    (hr : s + δ ≤ r) (hz : z ∈ closedBall q δ) :
    (orbit n n r r z).Infinite := by
  have neg_infinite {x : ℂ} (h : (orbit n n s s x).Infinite) :
      (orbit n n s s (-x)).Infinite :=
    infinite_of_injOn_mapsTo neg_injective.injOn (fun _ hx ↦ neg_mem_orbit hn hx) h
  have conj_infinite : (orbit n n s s (conj p)).Infinite :=
    infinite_of_injOn_mapsTo (f := conj) (Function.Involutive.injective conj_conj).injOn
      (fun _ hx ↦ conj_mem_orbit hn hx) hp
  have hq' : (orbit n n s s q).Infinite := by
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [hp, neg_infinite hp, conj_infinite, neg_infinite conj_infinite]
  have hle : s + dist q z ≤ r := by
    rw [dist_comm]
    linarith only [mem_closedBall.mp hz, hr]
  exact (CriticalRadius.infinite_orbit_add_dist hq' z).mono (orbit_mono n n hle hle z)


private theorem mem_hull_triangle {a b c p : ℂ}
    (h : 0 < orientedArea a b c) (hab : 0 ≤ orientedArea a b p)
    (hbc : 0 ≤ orientedArea b c p) (hca : 0 ≤ orientedArea c a p) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℂ) :=
  mem_convexHull_of_orientedArea (by simp) (by simp) (by simp) h hab hbc hca

/-- Vertical cuts and diagonals cover the truncated overlap sector by four triangles.
The cut at b permits additional subdivisions in the first strip. -/
theorem mem_overlap_sector_triangles {b w t : ℝ} (hb : 0 < b) (hbw : b < w)
    (hw : w < 1) (ht : 0 < t) (hx₀ : 0 ≤ p.re) (hxw : p.re ≤ w)
    (hy₀ : 0 ≤ p.im) (hyt : p.im ≤ (1 - p.re) * t) :
    let A : ℂ := ⟨0, 0⟩
    let B : ℂ := ⟨b, 0⟩
    let C : ℂ := ⟨w, 0⟩
    let D : ℂ := ⟨w, (1 - w) * t⟩
    let E : ℂ := ⟨0, t⟩
    let F : ℂ := ⟨b, (1 - b) * t⟩
    p ∈ convexHull ℝ ({A, B, E} : Set ℂ) ∨
    p ∈ convexHull ℝ ({B, E, F} : Set ℂ) ∨
    p ∈ convexHull ℝ ({B, C, D} : Set ℂ) ∨
    p ∈ convexHull ℝ ({B, D, F} : Set ℂ) := by
  dsimp only
  have hb' : 0 < 1 - b := by linarith
  have hw' : 0 < 1 - w := by linarith
  rcases le_total p.re b with hxb | hxb
  · rcases le_total (b * p.im) ((b - p.re) * t) with he | he
    · left
      apply mem_hull_triangle <;>
        simp only [orientedArea_eq, sub_zero, sub_self, zero_sub, zero_mul, mul_zero, neg_mul]
      · exact mul_pos hb ht
      · exact mul_nonneg hb.le hy₀
      · linarith only [he]
      · nlinarith only [mul_nonneg ht.le hx₀]
    · right
      left
      rw [pair_comm (⟨0, t⟩ : ℂ) ⟨b, (1 - b) * t⟩]
      apply mem_hull_triangle <;>
        simp only [orientedArea_eq, sub_zero, sub_self, zero_sub, zero_mul, neg_mul]
      · nlinarith only [mul_pos hb (mul_pos hb' ht)]
      · nlinarith only [mul_nonneg (mul_pos hb' ht).le (sub_nonneg.mpr hxb)]
      · nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hyt)]
      · linarith only [he]
  · rcases le_total ((w - b) * p.im) ((p.re - b) * ((1 - w) * t)) with he | he
    · right
      right
      left
      apply mem_hull_triangle <;>
        simp only [orientedArea_eq, sub_zero, sub_self, zero_sub, zero_mul, neg_mul]
      · exact mul_pos (sub_pos.mpr hbw) (mul_pos hw' ht)
      · exact mul_nonneg (sub_nonneg.mpr hbw.le) hy₀
      · nlinarith only [mul_nonneg (mul_pos hw' ht).le (sub_nonneg.mpr hxw)]
      · nlinarith only [he]
    · right
      right
      right
      apply mem_hull_triangle <;>
        simp only [orientedArea_eq, sub_zero, sub_self, zero_sub, zero_mul, mul_zero, neg_mul]
      · exact mul_pos (sub_pos.mpr hbw) (mul_pos hb' ht)
      · linarith only [he]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hbw.le) (sub_nonneg.mpr hyt)]
      · nlinarith only [mul_nonneg (mul_pos hb' ht).le (sub_nonneg.mpr hxb)]

end TDCSG.Supercritical

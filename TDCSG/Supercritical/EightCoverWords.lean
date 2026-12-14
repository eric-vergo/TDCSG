/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.EightCoverChord
import TDCSG.CriticalRadius.Eight

/-!
# Word certificates for the outer strips at order eight

The first rotation starts in the overlap. The remaining closed disk tests
are convex constraints on the initial point and are checked at the four
vertices of each strip.
-/

/-
Main statements:
* On the overlap in 0 ≤ x ≤ 1/5 and 0 ≤ y ≤ (1 - x)(√2 - 1),
  the word babbabAB reaches (4 - 3√2 - x, 4 - 3√2 - y).
* On the overlap in 2/5 ≤ x ≤ 1 and 0 ≤ y ≤ (1 - x)(√2 - 1),
  the word ab reaches (1 - √2 + y, √2 - 1 - x).
-/

public section

open Complex Metric Set TDCSG.CycQ
open scoped Real

namespace TDCSG.Supercritical.EightCover

local notation "s" => Real.sqrt 2
local notation "τ" => (s - 1)
local notation "R" => necklaceRadius 8

private theorem mem_trapezoid {p : ℂ} {a b t : ℝ} (hab : a < b) (ha : a ≤ p.re)
    (hb : p.re ≤ b) (hy : 0 ≤ p.im) (hyt : p.im ≤ (1 - p.re) * t) :
    p ∈ convexHull ℝ
      ({⟨a, 0⟩, ⟨b, 0⟩, ⟨b, (1 - b) * t⟩, ⟨a, (1 - a) * t⟩} : Set ℂ) := by
  let S : Set ℂ := {⟨a, 0⟩, ⟨b, 0⟩, ⟨b, (1 - b) * t⟩, ⟨a, (1 - a) * t⟩}
  let T := convexHull ℝ S
  have hT : Convex ℝ T := convex_convexHull ℝ S
  let v := (p.re - a) / (b - a)
  have hv₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hab).le
  have hv₁ : v ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have hv : v * (b - a) = p.re - a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have he (u w : ℝ) :
      (1 - v) • (⟨a, u⟩ : ℂ) + v • (⟨b, w⟩ : ℂ) =
        ⟨p.re, (1 - v) * u + v * w⟩ := by
    apply Complex.ext
    · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      linarith only [hv]
    · simp [real_smul, mul_im]
  have hbot : (⟨p.re, 0⟩ : ℂ) ∈ T := by
    have H := hT (subset_convexHull ℝ S (by simp [S] : (⟨a, 0⟩ : ℂ) ∈ S))
      (subset_convexHull ℝ S (by simp [S] : (⟨b, 0⟩ : ℂ) ∈ S))
      (sub_nonneg.mpr hv₁) hv₀ (by ring : (1 - v) + v = 1)
    simpa only [he, mul_zero, add_zero] using H
  let e := (1 - p.re) * t
  have htop : (⟨p.re, e⟩ : ℂ) ∈ T := by
    have H := hT
      (subset_convexHull ℝ S (by simp [S] : (⟨a, (1 - a) * t⟩ : ℂ) ∈ S))
      (subset_convexHull ℝ S (by simp [S] : (⟨b, (1 - b) * t⟩ : ℂ) ∈ S))
      (sub_nonneg.mpr hv₁) hv₀ (by ring : (1 - v) + v = 1)
    have he' : (1 - v) * ((1 - a) * t) + v * ((1 - b) * t) = e := by
      dsimp only [e]
      linear_combination -t * hv
    simpa only [he, he'] using H
  rcases hy.eq_or_lt with h | h
  · convert hbot using 1
    exact Complex.ext rfl h.symm
  have he₀ : 0 < e := h.trans_le hyt
  let u := p.im / e
  have hu₀ : 0 ≤ u := div_nonneg hy he₀.le
  have hu₁ : u ≤ 1 := (div_le_one he₀).mpr hyt
  have hu : u * e = p.im := div_mul_cancel₀ _ he₀.ne'
  have hmem := hT hbot htop (sub_nonneg.mpr hu₁) hu₀ (by ring : (1 - u) + u = 1)
  convert hmem using 1
  apply Complex.ext
  · simp [real_smul, mul_re]
    ring
  · simpa [real_smul, mul_im] using hu.symm

private def coords (x y : Quad 2) : CycQ 2 := ofQuad x + mulZeta (mulZeta (ofQuad y))

private theorem embed_coords (x y : Quad 2) :
    embed Eight.zeta (coords x y) = ⟨x.toReal, y.toReal⟩ := by
  simp only [coords, embed_add, embed_ofQuad Eight.isRoot_zeta, embed_mulZeta Eight.isRoot_zeta]
  rw [← mul_assoc Eight.zeta Eight.zeta, ← pow_two, Eight.zeta_sq]
  apply Complex.ext <;> simp [mul_re, mul_im]

private noncomputable def point (x : CycQ 2) : ℂ := embed Eight.zeta x / 10

private theorem point_coords (x y : Quad 2) :
    point (coords x y) = ⟨x.toReal / 10, y.toReal / 10⟩ := by
  rw [point, embed_coords]
  apply Complex.ext <;> simp only [div_ofNat_re, div_ofNat_im]

private def centerNumerator (l : Letter) : CycQ 2 := CycQ.smul 5 (CycQ.center l)

private def turn (l : Letter) (x : CycQ 2) : CycQ 2 :=
  centerNumerator l + rot l (x - centerNumerator l)

private theorem point_center (l : Letter) : point (centerNumerator l) = l.center := by
  simp [point, centerNumerator, embed_center]
  ring

private theorem point_turn (l : Letter) (x : CycQ 2) :
    point (turn l x) = l.glob 8 (point x) := by
  rw [Letter.glob, ← point_center l]
  simp only [point, turn, embed_add, embed_sub, embed_rot Eight.isRoot_zeta]
  ring

private def checkRest : List Letter → CycQ 2 → Bool
  | [], _ => true
  | l :: w, x => memOK ⟨300, -150⟩ 0 (centerNumerator l) x (ofInt 0) &&
      checkRest w (turn l x)

private def check : List Letter → CycQ 2 → Bool
  | [], _ => true
  | l :: w, x => checkRest w (turn l x)

private theorem disk_of_check {l : Letter} {x : CycQ 2}
    (hx : memOK ⟨300, -150⟩ 0 (centerNumerator l) x (ofInt 0) = true) :
    point x ∈ closedBall l.center R := by
  have hr : √((⟨300, -150⟩ : Quad 2).toReal) ≤ 5 * R := by
    rw [necklaceRadius_eight]
    norm_num [Quad.toReal]
    rw [show 300 + -(150 * s) = 25 * (12 - 6 * s) by ring, Real.sqrt_mul (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  have hm := mem_of_memOK Eight.isRoot_zeta hx (by simp) hr
  rw [mem_closedBall, pt, embed_ofInt, centerNumerator, embed_smul, embed_center] at hm
  have he : (5 * (2 * l.center)) / 2 = 5 * l.center := by ring
  have hep : embed Eight.zeta x / 2 = 5 * (point x) := by simp [point]; ring
  norm_num at hm
  rw [he, hep, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_ofNat] at hm
  rw [mem_closedBall, dist_eq_norm]
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 5)).mp hm

private theorem wordTarget_of_checkRest {w : List Letter} {x : CycQ 2}
    (h : checkRest w x = true) : point x ∈ wordTarget 8 R univ w := by
  induction w generalizing x with
  | nil => exact mem_univ _
  | cons l w ih =>
    rw [checkRest, Bool.and_eq_true] at h
    rw [wordTarget, mem_inter_iff, mem_preimage, ← point_turn]
    exact ⟨disk_of_check h.1, ih h.2⟩

private theorem overlapWordTarget_of_check {w : List Letter} {x : CycQ 2}
    (h : check w x = true) : point x ∈ overlapWordTarget 8 R univ w := by
  cases w with
  | nil => exact mem_univ _
  | cons l w =>
    rw [overlapWordTarget, mem_preimage, ← point_turn]
    exact wordTarget_of_checkRest h

private theorem applyWord_eq_globalWord_of_mem {p : ℂ} {w : List Letter}
    (hp : p ∈ wordTarget 8 R univ w) : applyWord 8 R w p = globalWord 8 w p := by
  induction w generalizing p with
  | nil => rfl
  | cons l w ih =>
    rw [wordTarget, mem_inter_iff, mem_preimage] at hp
    rw [applyWord, globalWord, Letter.perm_apply_of_mem hp.1, ih hp.2]

private theorem globalWord_mem_of_checked_vertices {p : ℂ} {w : List Letter}
    {a b c d : CycQ 2} (hp : p ∈ overlap R)
    (ht : p ∈ convexHull ℝ ({point a, point b, point c, point d} : Set ℂ))
    (ha : check w a = true) (hb : check w b = true)
    (hc : check w c = true) (hd : check w d = true) :
    globalWord 8 w p ∈ orbit 8 8 R R p := by
  have h : p ∈ overlapWordTarget 8 R univ w := by
    refine (convexHull_min ?_ (convex_overlapWordTarget convex_univ w)) ht
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      exact overlapWordTarget_of_check (by assumption)
  have h' : p ∈ wordTarget 8 R univ w := by
    cases w with
    | nil => exact h
    | cons l w =>
      have hl : p ∈ closedBall l.center R := by
        cases l
        exacts [hp.1, hp.1, hp.2, hp.2]
      exact ⟨hl, h⟩
  rw [← applyWord_eq_globalWord_of_mem h']
  exact applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _)

private theorem globalWord_add (w : List Letter) (p q : ℂ) :
    globalWord 8 w (p + q) =
      globalWord 8 w p + (w.map (Letter.factor 8)).prod * q := by
  induction w generalizing p q with
  | nil => simp [globalWord]
  | cons l w ih =>
    rw [globalWord, globalWord, List.map_cons, List.prod_cons,
      show l.glob 8 (p + q) = l.glob 8 p + l.factor 8 * q by simp [Letter.glob]; ring, ih]
    ring

private theorem globalWord_zero {w : List Letter} {c : CycQ 2} (h : runP w (ofInt 0) = c) :
    globalWord 8 w 0 = embed Eight.zeta c / 2 := by
  simpa [CycQ.pt, h] using globalWord_pt Eight.isRoot_zeta 0 w (ofInt 0) (ofInt 0)

private theorem embed_runQ (w : List Letter) (q : CycQ 2) :
    embed Eight.zeta (runQ w q) = (w.map (Letter.factor 8)).prod * embed Eight.zeta q := by
  induction w generalizing q with
  | nil => simp [runQ]
  | cons l w ih =>
    simp only [runQ, ih, embed_rot Eight.isRoot_zeta, List.map_cons, List.prod_cons]
    ring

private theorem factorProd {w : List Letter} {c : CycQ 2} (h : runQ w (ofInt 1) = c) :
    (w.map (Letter.factor 8)).prod = embed Eight.zeta c := by
  simpa [h] using (embed_runQ w (ofInt 1)).symm

open Letter

private def leftWord : List Letter := [b, a, b, b, a, b, aInv, bInv]
private def rightWord : List Letter := [a, b]

private theorem leftWord_eq (p : ℂ) :
    globalWord 8 leftWord p = ⟨4 - 3 * s - p.re, 4 - 3 * s - p.im⟩ := by
  have hc := globalWord_zero (w := leftWord) (c := coords ⟨8, -6⟩ ⟨8, -6⟩) (by decide)
  have hm := factorProd (w := leftWord) (c := ofInt (-1)) (by decide)
  rw [show p = 0 + p by simp, globalWord_add, hc, hm, embed_coords]
  apply Complex.ext <;> norm_num [Quad.toReal, div_re, div_im, mul_re, mul_im] <;> ring

private theorem rightWord_eq (p : ℂ) :
    globalWord 8 rightWord p = ⟨1 - s + p.im, s - 1 - p.re⟩ := by
  have hc := globalWord_zero (w := rightWord) (c := coords ⟨2, -2⟩ ⟨-2, 2⟩) (by decide)
  have hm := factorProd (w := rightWord) (c := coords ⟨0, 0⟩ ⟨-1, 0⟩) (by decide)
  rw [show p = 0 + p by simp, globalWord_add, hc, hm, embed_coords, embed_coords]
  apply Complex.ext <;> norm_num [Quad.toReal, div_re, div_im, mul_re, mul_im] <;> ring

/-- The left strip reaches the reflected chord's neighborhood using eight turns. -/
theorem left_word_mem {p : ℂ} (hp : p ∈ overlap R)
    (hx₀ : 0 ≤ p.re) (hx₁ : p.re ≤ 1 / 5) (hy₀ : 0 ≤ p.im) (hy₁ : p.im ≤ (1 - p.re) * τ) :
    (⟨4 - 3 * s - p.re, 4 - 3 * s - p.im⟩ : ℂ) ∈ orbit 8 8 R R p := by
  rw [← leftWord_eq]
  refine globalWord_mem_of_checked_vertices (w := leftWord)
    (a := coords ⟨0, 0⟩ ⟨0, 0⟩) (b := coords ⟨2, 0⟩ ⟨0, 0⟩)
    (c := coords ⟨2, 0⟩ ⟨-8, 8⟩) (d := coords ⟨0, 0⟩ ⟨-10, 10⟩)
    hp ?_ (by decide) (by decide) (by decide) (by decide)
  have H := mem_trapezoid (by norm_num : (0 : ℝ) < 1 / 5) hx₀ hx₁ hy₀ hy₁
  norm_num [point_coords, Quad.toReal]
  have he₂ : (-8 + 8 * s) / 10 = (1 - 1 / 5) * (s - 1) := by ring
  have he₃ : (-10 + 10 * s) / 10 = s - 1 := by ring
  rw [he₂, he₃]
  simpa only [sub_zero, one_mul] using H

/-- The right strip reaches the reflected chord's neighborhood with a turn about each centre. -/
theorem right_word_mem {p : ℂ} (hp : p ∈ overlap R)
    (hx₀ : 2 / 5 ≤ p.re) (hx₁ : p.re ≤ 1) (hy₀ : 0 ≤ p.im) (hy₁ : p.im ≤ (1 - p.re) * τ) :
    (⟨1 - s + p.im, s - 1 - p.re⟩ : ℂ) ∈ orbit 8 8 R R p := by
  rw [← rightWord_eq]
  refine globalWord_mem_of_checked_vertices (w := rightWord)
    (a := coords ⟨4, 0⟩ ⟨0, 0⟩) (b := coords ⟨10, 0⟩ ⟨0, 0⟩)
    (c := coords ⟨10, 0⟩ ⟨0, 0⟩) (d := coords ⟨4, 0⟩ ⟨-6, 6⟩)
    hp ?_ (by decide) (by decide) (by decide) (by decide)
  have H := mem_trapezoid (by norm_num : (2 / 5 : ℝ) < 1) hx₀ hx₁ hy₀ hy₁
  norm_num [point_coords, Quad.toReal]
  have he : (-6 + 6 * s) / 10 = (1 - 2 / 5) * (s - 1) := by ring
  rw [he]
  simpa only [sub_self, zero_mul, insert_idem] using H

end TDCSG.Supercritical.EightCover

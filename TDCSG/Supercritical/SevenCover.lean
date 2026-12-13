/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.SevenCoverBounds
import all TDCSG.CriticalRadius.SevenUpper
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module

/-!
# Four triangles for order seven

The vertices are quarter combinations of the origin, the right centre and the
upper lens corner. The coefficient model from `SevenUpper` encodes their numerators
with denominator sixteen. Each vertex has an exact certificate for a path into the
central ball. Interpolating the radius together with the point preserves strict
entry away from the upper corner.
-/

public section

open Metric Set Complex
open TDCSG.Seven TDCSG.Seven.Coeffs TDCSG.CriticalRadius.FoldedWalk
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

namespace SevenCover

local notation "R" => necklaceRadius 7

/-- The seeds following the prescribed turns into the target. -/
private noncomputable def good (r : ℝ) : List Letter → Set ℂ
  | [] => closedBall 0 (43 / 100)
  | l :: w => closedBall l.center r ∩ l.glob 7 ⁻¹' good r w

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
    · change l.glob 7 _ ∈ good _ w
      have he : l.glob 7 (a • x + b • y) = a • l.glob 7 x + b • l.glob 7 y := by
        rw [eq_sub_of_add_eq hab]
        simp only [real_smul, Letter.glob]
        push_cast
        ring
      rw [he]
      exact ih hx.2 hy.2

/-- Radius bounds interpolate with the seeds. Only the upper corner may need equality. -/
private def certified (w : List Letter) : Set ℂ :=
  {x | ∃ r ≤ R, x ∈ good r w ∧ (r = R → x = necklacePoint 7)}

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
    ‖applyWord 7 r w x‖ ≤ 43 / 100 := by
  induction w generalizing x with
  | nil => simpa [good, applyWord, mem_closedBall] using hx
  | cons l w ih =>
    rw [good] at hx
    rw [applyWord, Letter.perm_apply_of_mem hx.1]
    exact ih hx.2

local notation "ζ" => zeta 7

/-- Coefficients for the grid point indexed by two quarter units. -/
private def vertex (i j : ℤ) : Coeffs :=
  ⟨4 * i, 4 * j, -4 * j, 4 * j, -4 * j, 4 * j, -4 * j⟩

private theorem tip_identity :
    ζ - ζ ^ 2 + ζ ^ 3 - ζ ^ 4 + ζ ^ 5 - ζ ^ 6 = necklacePoint 7 := by
  have hp := Necklace.necklacePoint_first (n := 7) (by decide)
  rw [Function.iterate_one, rotation, leftCenter] at hp
  change -1 + Letter.factor 7 .a * (necklacePoint 7 - -1) = _ at hp
  have hζ : ζ * Letter.factor 7 .a = 1 := by
    rw [mul_comm]
    simpa using factor_pow_mul_zeta_pow 7 1
  have he : ζ * (1 - necklacePoint 7) = 1 + necklacePoint 7 := by
    linear_combination (1 + necklacePoint 7) * hζ - ζ * hp
  have hn : ζ + 1 ≠ 0 := by
    intro h
    have h' := zeta_pow_order (n := 7) (by decide)
    rw [eq_neg_of_add_eq_zero_left h] at h'
    norm_num at h'
  apply mul_left_cancel₀ hn
  linear_combination he - zeta_pow_order (n := 7) (by decide)

private theorem vertex_point (i j : ℤ) :
    (vertex i j).point = ((i : ℝ) / 4) • (1 : ℂ) + ((j : ℝ) / 4) • necklacePoint 7 := by
  simp only [point, value, vertex, ← tip_identity, real_smul]
  push_cast
  ring

private def center (l : Letter) : Coeffs :=
  match l with
  | .a | .aInv => vertex (-4) 0
  | .b | .bInv => vertex 4 0

private theorem center_point (l : Letter) : (center l).point = l.center := by
  cases l <;> norm_num [center, vertex_point, Letter.center, leftCenter, rightCenter, real_smul]

private def exponent : Letter → ℕ
  | .a | .b => 6
  | .aInv | .bInv => 1

private theorem factor_eq (l : Letter) : ζ ^ exponent l = l.factor 7 := by
  have hc : ζ ^ 6 = Letter.factor 7 .a := by
    rw [← conj_zeta, ← conj_factor_a 7, starRingEnd_self_apply]
  cases l
  exacts [hc, pow_one _, hc, pow_one _]

private def turn (l : Letter) (v : Coeffs) : Coeffs :=
  center l + rotateBy (exponent l) (v - center l)

private theorem point_turn (l : Letter) (v : Coeffs) :
    (turn l v).point = l.glob 7 v.point := by
  rw [turn, point_add, point_rotateBy, point_sub, center_point, factor_eq, Letter.glob]

/-- A squared radius in the units of the doubled squared numerator. -/
private def inner : Quadratic := ⟨2048, 0, 0⟩

private def outer : Quadratic := ⟨4096, -4096, 2048⟩

private def fits (q : Quadratic) (k : ℤ) (x : Coeffs) : Bool :=
  let d := (x.star.mul x).twiceReal
  decide (0 ≤ (Quadratic.mk (q.a - k * d.a) (q.b - k * d.b) (q.c - k * d.c)).lower)

private theorem fits_sound {q : Quadratic} {k : ℤ} {x : Coeffs} (h : fits q k x = true) :
    k * (512 * ‖x.point‖ ^ 2) ≤ q.value := by
  rw [← twiceNormSq]
  unfold fits at h
  have h' := Quadratic.nonneg (of_decide_eq_true h)
  simp only [Quadratic.value] at h' ⊢
  push_cast at h'
  linarith only [h']

private def check (q : Quadratic) : List Letter → Coeffs → Bool
  | [], x => fits ⟨59168, 0, 0⟩ 625 x
  | l :: w, x => fits q 1 (x - center l) && check q w (turn l x)

private theorem good_of_check {q : Quadratic} {r : ℝ} {w : List Letter} {x : Coeffs}
    (hr : 0 ≤ r) (hq : q.value = 512 * r ^ 2) (h : check q w x = true) :
    x.point ∈ good r w := by
  induction w generalizing x with
  | nil =>
    rw [check] at h
    have ht := fits_sound h
    norm_num [Quadratic.value] at ht
    rw [good, mem_closedBall, dist_zero_right]
    nlinarith
  | cons l w ih =>
    rw [check, Bool.and_eq_true] at h
    rw [good, mem_inter_iff, mem_preimage, ← point_turn]
    refine ⟨?_, ih h.2⟩
    rw [mem_closedBall, dist_eq_norm]
    have ht := fits_sound h.1
    rw [point_sub, center_point, hq, Int.cast_one, one_mul] at ht
    nlinarith

private theorem strict_vertex {w : List Letter} {v : Coeffs} (h : check inner w v = true) :
    v.point ∈ certified w :=
  ⟨2, two_lt_necklaceRadius_seven.le,
    good_of_check (by norm_num) (by norm_num [inner, Quadratic.value]) h,
    fun h ↦ (two_lt_necklaceRadius_seven.ne h).elim⟩

private theorem tip_vertex {w : List Letter} (h : check outer w (vertex 0 4) = true) :
    (vertex 0 4).point ∈ certified w :=
  ⟨R, le_rfl,
    good_of_check (Real.sqrt_nonneg _) (by
      rw [necklaceRadius_seven_sq]
      norm_num [outer, Quadratic.value]
      ring) h,
    fun _ ↦ by norm_num [vertex_point]⟩

private theorem cover {w : List Letter} {x y z : Coeffs} {p : ℂ}
    (hx : check inner w x = true) (hy : check inner w y = true) (hz : z.point ∈ certified w)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (he : a • x.point + b • y.point + c • z.point = p) :
    ∃ r ≤ R, (r = R → p = necklacePoint 7) ∧
      ∃ t ∈ orbit 7 7 r r p, ‖t‖ ≤ 43 / 100 := by
  have h := (certified_convex w).sum_mem
    (t := Finset.univ) (w := ![a, b, c]) (z := ![x.point, y.point, z.point])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simpa [Fin.sum_univ_succ, add_assoc] using hs)
    (by intro i _; fin_cases i <;> simp [strict_vertex hx, strict_vertex hy, hz])
  have hp : p ∈ certified w := by
    rw [← he]
    simpa [Fin.sum_univ_succ, ← add_assoc] using h
  obtain ⟨r, hr, hgood, hex⟩ := hp
  exact ⟨r, hr, hex, _, applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _), good_target hgood⟩

end SevenCover

open SevenCover Letter

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- Kernel reduction checks the twelve cyclotomic vertex certificates in this proof.
/-- Every seed in the triangle reaches the central ball. Only the upper corner can
require the full necklace radius. -/
theorem seven_cover_radius {p : ℂ}
    (hp : p ∈ convexHull ℝ ({0, 1, necklacePoint 7} : Set ℂ)) :
    ∃ r ≤ necklaceRadius 7, (r = necklaceRadius 7 → p = necklacePoint 7) ∧
      ∃ z ∈ orbit 7 7 r r p, ‖z‖ ≤ 43 / 100 := by
  rw [convexHull_insert (insert_nonempty _ _), convexJoin_singleton_left, convexHull_pair] at hp
  obtain ⟨_, ⟨u, v, hu, hv, huv, rfl⟩, e, d, he, hd, hed, rfl⟩ := mem_iUnion₂.mp hp
  let x := d * u
  let y := d * v
  have hx : 0 ≤ x := mul_nonneg hd hu
  have hy : 0 ≤ y := mul_nonneg hd hv
  have hxy : x + y ≤ 1 := by unfold x y; rw [← mul_add, huv]; linarith
  rw [smul_zero, zero_add, smul_add, smul_smul, smul_smul]
  rcases le_total y x with h | h
  · rcases le_total (4 * x + 2 * y) 3 with h' | h'
    · refine cover (w := [b, a, b, aInv, bInv, aInv])
        (x := vertex 0 0) (y := vertex 3 0) (z := vertex 2 2)
        (by decide) (by decide) (strict_vertex (by decide))
        (1 - (4 * x + 2 * y) / 3) (4 * (x - y) / 3) (2 * y)
        (by linarith) (by linarith) (by positivity) (by ring) ?_
      norm_num only [vertex_point, Int.cast_ofNat, Int.cast_zero]
      unfold x y
      module
    · refine cover (w := [b, a, b, b, a])
        (x := vertex 4 0) (y := vertex 2 2) (z := vertex 3 0)
        (by decide) (by decide) (strict_vertex (by decide))
        (4 * x + 2 * y - 3) (2 * y) (4 - 4 * x - 4 * y)
        (by linarith) (by positivity) (by linarith) (by ring) ?_
      norm_num only [vertex_point, Int.cast_ofNat, Int.cast_zero]
      unfold x y
      module
  · rcases le_total y (3 * x) with h' | h'
    · refine cover (w := [b, a, b]) (x := vertex 2 2) (y := vertex 1 3) (z := vertex 0 0)
        (by decide) (by decide) (strict_vertex (by decide))
        (3 * x - y) (2 * (y - x)) (1 - x - y)
        (by linarith) (by linarith) (by linarith) (by ring) ?_
      norm_num only [vertex_point, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      unfold x y
      module
    · refine cover (w := [aInv, bInv, aInv, aInv, bInv, aInv])
        (x := vertex 1 3) (y := vertex 0 0) (z := vertex 0 4)
        (by decide) (by decide) (tip_vertex (by decide))
        (4 * x) (1 - x - y) (y - 3 * x)
        (by positivity) (by linarith) (by linarith) (by ring) ?_
      norm_num only [vertex_point, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      unfold x y
      module

/-- Every point in the fundamental triangle reaches the target at the necklace radius. -/
theorem seven_cover {p : ℂ} (hp : p ∈ convexHull ℝ ({0, 1, necklacePoint 7} : Set ℂ)) :
    ∃ z ∈ orbit 7 7 (necklaceRadius 7) (necklaceRadius 7) p, ‖z‖ ≤ 43 / 100 := by
  obtain ⟨r, hr, _, z, hz, h⟩ := seven_cover_radius hp
  exact ⟨z, orbit_mono 7 7 hr hr p hz, h⟩

end TDCSG.Supercritical

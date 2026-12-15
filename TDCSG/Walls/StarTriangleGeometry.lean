/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarTrianglePair
public import TDCSG.Walls.Coset

/-!
# A unique three-site placement

Take displacements zero and ten plus or minus a purely imaginary
cyclotomic chord. Placing the first site at the left tip makes both
other sites touch the right circle.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical TDCSG.Walls.OrbitMeter
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Walls.StarModel.StarTriangle

local notation "T" => seedThreshold 5

/-- Upper right vertex label. -/
def upper : Label := cosetOffset + (basis 1 - basis 4)

/-- Lower right vertex label. -/
def lower : Label := cosetOffset - (basis 1 - basis 4)

/-- The pattern containing the reference label and the two right vertices. -/
def triangle : Set Label := {0, upper, lower}

/-- Least radius permitting the triangle. -/
noncomputable def radius : ℝ := (18 + φ) / 4

/-- The leftmost point of the union at this radius. -/
noncomputable def seed : ℂ := -1 - (radius : ℂ)

/-- Vertical displacement from the horizontal axis at either right vertex. -/
noncomputable def side : ℂ := 2 * (zeta - zeta ^ 4)

theorem side_re : side.re = 0 := by
  rw [side, two_mul, Complex.add_re, Complex.sub_re, re_zeta, re_zeta_pow_four]
  ring

theorem side_im_sq : side.im ^ 2 = 8 + 4 * φ := by
  have h := Complex.sq_norm zeta
  rw [norm_zeta, Complex.normSq_apply, re_zeta] at h
  rw [side, two_mul, Complex.add_im, Complex.sub_im, ← conj_zeta, Complex.conj_im]
  nlinarith [Real.goldenRatio_sq]

theorem upper_disp : 2 * proj upper = 10 + side := by
  rw [upper, map_add, proj_cosetOffset, map_sub, proj_basis, proj_basis, side]
  norm_num [dir]
  ring

theorem lower_disp : 2 * proj lower = 10 - side := by
  rw [lower, map_sub, proj_cosetOffset, map_sub, proj_basis, proj_basis, side]
  norm_num [dir]
  ring

theorem triangle_weights : ∀ a ∈ triangle, weight a = 0 := by
  simp [triangle, upper, lower, weight_cosetOffset]

theorem triangle_finite : triangle.Finite := ((finite_singleton lower).insert upper).insert 0

theorem triangle_ncard : triangle.ncard = 3 := by
  refine ncard_eq_three.mpr ⟨0, upper, lower, ?_, ?_, ?_, rfl⟩
  · intro h
    have he := upper_disp
    rw [← h, map_zero, mul_zero] at he
    have := congrArg Complex.re he
    norm_num [side_re] at this
  · intro h
    have he := lower_disp
    rw [← h, map_zero, mul_zero] at he
    have := congrArg Complex.re he
    norm_num [side_re] at this
  · intro h
    have he := upper_disp
    rw [h, lower_disp] at he
    have hi := congrArg Complex.im he
    norm_num at hi
    have hz : side.im = 0 := by linarith
    have hsq := side_im_sq
    rw [hz] at hsq
    linarith [Real.goldenRatio_pos]

theorem radius_bounds : 4 < radius ∧ radius < 5 := by
  unfold radius
  constructor <;> linarith [Real.goldenRatio_pos, Real.goldenRatio_lt_two]

theorem necklace_lt_radius : necklaceRadius 5 < radius := by
  rw [necklaceRadius_five]
  have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.sqrt_nonneg 5]⟩
  linarith [radius_bounds.1]

theorem critical_lt_radius : criticalRadius 5 < radius :=
  criticalRadius_five_lt_necklaceRadius.trans necklace_lt_radius

private theorem right_contact :
    (8 - radius) ^ 2 + side.im ^ 2 = radius ^ 2 := by
  rw [side_im_sq, radius]
  ring

private theorem seed_placement : ∀ a ∈ triangle, T (seed + 2 * proj a) ≤ radius := by
  intro a ha
  change seed + 2 * proj a ∈ closedSublevel radius
  rw [(closedSublevel_eq_closedUnion_iff critical_lt_radius.le).mpr necklace_lt_radius.le]
  have hr : 0 ≤ radius := by linarith [radius_bounds.1]
  rcases ha with rfl | rfl | rfl
  · left
    rw [leftDisk, mem_closedBall, dist_eq_norm, map_zero, mul_zero, add_zero, seed, leftCenter,
      sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_of_nonneg hr]
  · right
    rw [rightDisk, mem_closedBall, dist_eq_norm, upper_disp]
    apply le_of_sq_le_sq _ hr
    rw [Complex.sq_norm, Complex.normSq_apply, seed, rightCenter]
    norm_num [side_re]
    nlinarith [right_contact]
  · right
    rw [rightDisk, mem_closedBall, dist_eq_norm, lower_disp]
    apply le_of_sq_le_sq _ hr
    rw [Complex.sq_norm, Complex.normSq_apply, seed, rightCenter]
    norm_num [side_re]
    nlinarith [right_contact]

private theorem right_bound {z : ℂ} (hz : T z ≤ radius) (hp : 0 ≤ z.re) :
    (z.re - 1) ^ 2 + z.im ^ 2 ≤ radius ^ 2 := by
  have aux (c : ℂ) (h : z ∈ closedBall c radius) :
      (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤ radius ^ 2 := by
    rw [mem_closedBall, dist_eq_norm] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    simpa only [sq] using hsq
  rcases closedSublevel_subset_closedUnion radius hz with h | h
  · have hb := aux (-1) h
    norm_num at hb
    nlinarith
  · simpa using aux 1 h

/-- The three sites fit at the specified radius exactly at the given seed. -/
theorem placement_iff (p : ℂ) :
    (∀ a ∈ triangle, T (p + 2 * proj a) ≤ radius) ↔ p = seed := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp.symm ▸ seed_placement⟩
  have hp : T p ≤ radius := by simpa using h 0 (by simp [triangle])
  have hle := (Complex.abs_re_le_norm p).trans (norm_le_add_one hp)
  have hleft : -1 - radius ≤ p.re := by linarith [(abs_le.mp hle).1]
  have hu := h upper (by simp [triangle])
  have hl := h lower (by simp [triangle])
  rw [upper_disp] at hu
  rw [lower_disp] at hl
  have hu' := right_bound hu (by norm_num [side_re]; linarith [radius_bounds.2])
  have hl' := right_bound hl (by norm_num [side_re]; linarith [radius_bounds.2])
  norm_num [side_re] at hu' hl'
  have hh : (p.re + 9) ^ 2 + p.im ^ 2 ≤ (8 - radius) ^ 2 := by
    nlinarith [right_contact]
  have hpos : 0 < 8 - radius := by linarith [radius_bounds.2]
  have he : p.re = -1 - radius := by
    apply le_antisymm _ hleft
    by_contra! hgt
    nlinarith [sq_nonneg p.im, pow_lt_pow_left₀
      (show 8 - radius < p.re + 9 by linarith) hpos.le (by decide : 2 ≠ 0)]
  have hi : p.im = 0 := by
    rw [he] at hh
    nlinarith [sq_nonneg p.im]
  apply Complex.ext <;> simp [he, hi, seed]

theorem threshold_seed : T seed = radius := by
  have h : T seed ≤ radius := by simpa using seed_placement 0 (by simp [triangle])
  have hle := (Complex.abs_re_le_norm seed).trans (norm_le_add_one (y := seed) le_rfl)
  have hh := (abs_le.mp hle).1
  rw [show seed.re = -1 - radius by simp [seed]] at hh
  exact le_antisymm h (by linarith)

theorem triangle_minimum : IsLeast (placementRadii triangle) radius := by
  refine ⟨⟨seed, seed_placement⟩, ?_⟩
  rintro s ⟨p, hp⟩
  by_contra! hs
  have he := (placement_iff p).mp fun a ha ↦ (hp a ha).trans hs.le
  have h : T p ≤ s := by simpa using hp 0 (by simp [triangle])
  rw [he, threshold_seed] at h
  exact hs.not_ge h

end TDCSG.Walls.StarModel.StarTriangle

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CommonRadiusField
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.FrameThreshold
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Circle intersections in the common radius field

For distinct algebraic centers, both coordinates of every intersection of the two
circles of radius `r` lie in the common radius field. Algebraic affine maps preserve
coordinate membership, so the same holds throughout each equal-disk orbit.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Metric IntermediateField

local notation "K" => (algebraicClosure ℚ ℂ)

variable {n : ℕ} {p c d x : ℂ} {r s : ℝ} {F : IntermediateField K ℂ}

private theorem mem_of_isAlgebraic (hx : IsAlgebraic ℚ x) : x ∈ F :=
  F.algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr hx⟩

private theorem ofReal_mem_of_isAlgebraic {a : ℝ} (ha : IsAlgebraic ℚ a) : (a : ℂ) ∈ F :=
  mem_of_isAlgebraic ((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr ha)

private theorem coords_mem_of_affine {u b : ℂ} (hu : IsAlgebraic ℚ u) (hb : IsAlgebraic ℚ b)
    (hp : (p.re : ℂ) ∈ F ∧ (p.im : ℂ) ∈ F) :
    ((u * p + b).re : ℂ) ∈ F ∧ ((u * p + b).im : ℂ) ∈ F := by
  have hre := ofReal_mem_of_isAlgebraic (F := F) (isAlgebraic_re hu)
  have him := ofReal_mem_of_isAlgebraic (F := F) (isAlgebraic_im hu)
  simp only [add_re, mul_re, add_im, mul_im, ofReal_add, ofReal_mul, ofReal_sub]
  exact ⟨add_mem (sub_mem (mul_mem hre hp.1) (mul_mem him hp.2))
    (ofReal_mem_of_isAlgebraic (isAlgebraic_re hb)),
    add_mem (add_mem (mul_mem hre hp.2) (mul_mem him hp.1))
      (ofReal_mem_of_isAlgebraic (isAlgebraic_im hb))⟩

private theorem exists_algebraic_re_of_mem_sphere_pair
    (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d) (hne : c ≠ d)
    (hpc : p ∈ sphere c r) (hpd : p ∈ sphere d r) :
    ∃ u z : ℂ, IsAlgebraic ℚ u ∧ p = u * z + c ∧ 0 < z.re ∧
      IsAlgebraic ℚ z.re ∧ z.im ^ 2 + z.re ^ 2 = r ^ 2 := by
  -- Measure p from c in the unit direction from c to d.
  let D := dist d c
  have hD : 0 < D := dist_pos.mpr hne.symm
  have hDa : IsAlgebraic ℚ D := isAlgebraic_dist hd hc
  let u := (d - c) / (D : ℂ)
  have hu : IsAlgebraic ℚ u := by
    dsimp only [u]
    rw [div_eq_mul_inv]
    exact (hd.sub hc).mul ((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr hDa).inv
  have hnorm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, norm_real, Real.norm_of_nonneg hD.le, ← dist_eq_norm]
    exact div_self hD.ne'
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
  let z := (p - c) / u
  have hp : p = u * z + c := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ hu₀, sub_add_cancel]
  have hz : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_div, hnorm, div_one, ← dist_eq_norm, mem_sphere.mp hpc]
  have hz' : ‖z - D‖ = r := by
    have he : z - D = (p - d) / u := by
      have hd' : (d - c) / u = (D : ℂ) := div_div_cancel₀ (sub_ne_zero.mpr hne.symm)
      dsimp only [z]
      rw [← hd', ← sub_div, sub_sub_sub_cancel_right]
    rw [he, norm_div, hnorm, div_one, ← dist_eq_norm, mem_sphere.mp hpd]
  -- Equal distances put the real part exactly halfway between the centers.
  have hre : z.re = D / 2 := by
    have he := congrArg (fun x : ℝ ↦ x ^ 2) (hz.trans hz'.symm)
    simp only [Complex.sq_norm, normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im,
      sub_zero] at he
    apply mul_left_cancel₀ hD.ne'
    linear_combination he / 2
  refine ⟨u, z, hu, hp, hre.symm ▸ half_pos hD, ?_, ?_⟩
  · rw [hre, div_eq_mul_inv]
    exact hDa.mul (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).inv
  · rw [← sq_norm_sub_sq_re, sub_add_cancel, hz]

/-- Both coordinates of a point on two distinct circles of equal radius and algebraic
centers belong to the common field of that radius. -/
theorem coords_mem_commonRadiusField_of_mem_sphere_pair
    (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d) (hne : c ≠ d)
    (hpc : p ∈ sphere c r) (hpd : p ∈ sphere d r) :
    (p.re : ℂ) ∈ commonRadiusField r ∧ (p.im : ℂ) ∈ commonRadiusField r := by
  obtain ⟨u, z, hu, rfl, hz, halg, he⟩ :=
    exists_algebraic_re_of_mem_sphere_pair hc hd hne hpc hpd
  exact coords_mem_of_affine hu hc ⟨ofReal_mem_of_isAlgebraic halg,
    ofReal_mem_commonRadiusField_of_pos_sq_add_sq hz halg he⟩

/-- An intersection point of two distinct equal-radius circles with algebraic centers
lies in the common radius field. -/
theorem mem_commonRadiusField_of_mem_sphere_pair
    (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d) (hne : c ≠ d)
    (hpc : p ∈ sphere c r) (hpd : p ∈ sphere d r) : p ∈ commonRadiusField r := by
  obtain ⟨hre, him⟩ := coords_mem_commonRadiusField_of_mem_sphere_pair hc hd hne hpc hpd
  rw [← re_add_im p]
  exact add_mem hre (mul_mem him (mem_of_isAlgebraic (isIntegral_I ℚ).isAlgebraic))

/-- Coordinate membership in the common field is preserved throughout the equal-disk
orbit, even if the disks have a different radius. -/
theorem coords_mem_commonRadiusField_of_mem_orbit (hn : n ≠ 0)
    (hp : (p.re : ℂ) ∈ commonRadiusField r ∧ (p.im : ℂ) ∈ commonRadiusField r)
    (hx : x ∈ orbit n n s s p) :
    (x.re : ℂ) ∈ commonRadiusField r ∧ (x.im : ℂ) ∈ commonRadiusField r := by
  rw [← image_reachableFrames_eq_orbit hn] at hx
  obtain ⟨⟨u, b⟩, hf, rfl⟩ := hx
  exact coords_mem_of_affine (isAlgebraic_of_pow_eq_one hn (ReachableFrame.pow_fst_eq_one hf hn))
    (ReachableFrame.isAlgebraic_snd hf hn) hp

/-- If a seed belongs to the common field, its full equal-disk orbit lies in that field. -/
theorem mem_commonRadiusField_of_mem_orbit (hn : n ≠ 0)
    (hp : p ∈ commonRadiusField r) (hx : x ∈ orbit n n s s p) : x ∈ commonRadiusField r := by
  rw [← image_reachableFrames_eq_orbit hn] at hx
  obtain ⟨⟨u, b⟩, hf, rfl⟩ := hx
  have hu := isAlgebraic_of_pow_eq_one hn (ReachableFrame.pow_fst_eq_one hf hn)
  exact add_mem (mul_mem (mem_of_isAlgebraic hu) hp)
    (mem_of_isAlgebraic (ReachableFrame.isAlgebraic_snd hf hn))

end TDCSG.CriticalRadius

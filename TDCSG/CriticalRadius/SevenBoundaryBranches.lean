/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenTipOrbit
public import TDCSG.CriticalRadius.UniqueBoundary
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SevenClosePair
import TDCSG.CriticalRadius.SevenDirectionGeometry
import TDCSG.CriticalRadius.SevenUpper
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.CriticalRadius.WidthContacts

/-!
# Order-seven boundary branches

A point of an infinite orbit on one critical circle has at most two rotations
about that center in the other closed disk. The estimate holds at limiting
boundary vertices without any transcendence assumption. When the height support
forces all boundary contacts to be rotations about one center, a strict split
has exactly two boundary points with infinite strict orbits.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped ComplexConjugate Real

namespace TDCSG.Seven

open CriticalRadius

local notation "R" => criticalRadius 7
local notation "ζ" => FoldedWalk.zeta 7

variable {x y d p u v : ℂ}

private theorem finite_orbit_of_near_axis (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (h : dist y d = R) (h' : dist y (-d) ≤ R) (hre : |y.re| ≤ 0.02) :
    (orbit 7 7 R R y).Finite := by
  have hR := dist_nonneg.trans h.le
  have hup := pow_le_pow_left₀ hR criticalRadius_le_closePair 2
  have hi : 1.2 ≤ |y.im| ∧ |y.im| ≤ 1.28 := by
    rw [← sq_le_sq₀ (by norm_num) (abs_nonneg _),
      ← sq_le_sq₀ (abs_nonneg y.im) (by norm_num : (0 : ℝ) ≤ 1.28), sq_abs]
    have h₁ := congrArg (· ^ 2) h
    have h₂ := pow_le_pow_left₀ dist_nonneg h' 2
    have hre' := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hre
    rw [sq_abs] at hre'
    rcases hd with rfl | rfl <;>
      norm_num [dist_sq_eq_re_im, leftCenter, rightCenter] at h₁ h₂ <;>
      constructor <;> linarith only [h₁, h₂, sq_criticalRadius_lower, hup,
        (abs_le.mp hre).1, (abs_le.mp hre).2, hre', sq_nonneg y.re]
  let t := √(R ^ 2 - 1)
  have ht : t ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by linarith [sq_criticalRadius_lower])
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hlo : 1.2 ≤ t := (sq_le_sq₀ (by norm_num) ht₀).mp
    (by linarith only [ht, sq_criticalRadius_lower])
  have hhi : t ≤ 1.28 := (sq_le_sq₀ ht₀ (by norm_num)).mp (by linarith only [ht, hup])
  obtain ⟨s, hs, hdist⟩ : ∃ s : ℝ, s ^ 2 = R ^ 2 - 1 ∧ |y.im - s| ≤ 0.08 := by
    rcases le_total 0 y.im with hsign | hsign
    · rw [abs_of_nonneg hsign] at hi
      exact ⟨t, ht, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos hsign] at hi
      exact ⟨-t, by rwa [neg_sq], abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let z : ℂ := ⟨0, s⟩
  have hz : dist y z ≤ 0.083 := by
    apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_sq_eq_re_im]
    change (y.re - 0) ^ 2 + (y.im - s) ^ 2 ≤ _
    rw [sub_zero]
    have h₁ := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hre
    have h₂ := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hdist
    rw [sq_abs] at h₁ h₂
    linarith only [h₁, h₂]
  apply finite_orbit_of_add_dist_common_boundary_le (y := z)
  · rw [← sq_eq_sq₀ dist_nonneg hR, dist_sq_eq_re_im]
    norm_num [z, leftCenter]
    linarith only [hs]
  · rw [← sq_eq_sq₀ dist_nonneg hR, dist_sq_eq_re_im]
    norm_num [z, rightCenter]
    linarith only [hs]
  · linarith only [hz, criticalRadius_le_closePair]

private theorem projection_gt (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hx : ‖x‖ = R) (h : (orbit 7 7 R R (d + x)).Infinite)
    (h' : dist (d + x) (-d) ≤ R) : 1.02 < (-d * x).re := by
  by_contra! hsmall
  apply h
  apply finite_orbit_of_near_axis hd (by rw [dist_eq_norm, add_sub_cancel_left, hx]) h'
  have h₁ := congrArg (· ^ 2) hx
  have h₂ := pow_le_pow_left₀ dist_nonneg h' 2
  rw [Complex.sq_norm, normSq_apply] at h₁
  rcases hd with rfl | rfl <;>
    norm_num [leftCenter, rightCenter, dist_sq_eq_re_im, abs_le] at h₂ hsmall ⊢ <;>
    constructor <;> linarith only [h₁, h₂, hsmall]

private theorem norm_zeta_add_conj_le : ‖ζ + conj ζ‖ ≤ 1.25 := by
  rw [add_conj, norm_real, Real.norm_eq_abs, Coeffs.zeta_re, abs_le]
  constructor <;> linarith only [Coeffs.theta_bounds.1, Coeffs.theta_bounds.2]

private theorem root_neighbor_of_norm_one_add_gt (hu : u ^ 7 = 1)
    (hu₁ : u ≠ 1) (h : 1.25 < ‖1 + u‖) : u = ζ ∨ u = conj ζ := by
  have hζ : IsPrimitiveRoot ζ 7 := by
    simpa only [FoldedWalk.zeta_eq_exp] using Complex.isPrimitiveRoot_exp 7 (by decide)
  have hnorm : ‖ζ‖ = 1 := Letter.norm_factor 7 .aInv
  have h₂ : ‖1 + ζ ^ 2‖ ≤ 1.25 := by
    have he : 1 + ζ ^ 2 = (ζ + conj ζ) * ζ := by
      rw [add_mul, mul_comm (conj ζ), mul_conj', hnorm]
      push_cast
      ring
    rw [he, norm_mul, hnorm, mul_one]
    exact norm_zeta_add_conj_le
  have h₃ : ‖1 + ζ ^ 3‖ ≤ 1.25 := by
    have he := parallelogram_law_with_norm ℂ (1 : ℂ) (ζ ^ 3)
    rw [norm_one, norm_pow, hnorm] at he
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    have hlt := pow_le_pow_left₀ (by norm_num) one_point_nine_lt_norm_one_sub_zeta_cube.le 2
    linarith only [he, hlt]
  have hflip (i j : ℕ) (hij : i + j = 7) : ‖1 + ζ ^ i‖ = ‖1 + ζ ^ j‖ := by
    calc
      _ = ‖(1 + ζ ^ i) * ζ ^ j‖ := by rw [norm_mul, norm_pow, hnorm, one_pow, mul_one]
      _ = _ := by rw [add_mul, one_mul, ← pow_add, hij, hζ.pow_eq_one, add_comm]
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hu
  interval_cases i
  · exact (hu₁ (pow_zero _)).elim
  · exact Or.inl (pow_one _)
  · exact (h₂.not_gt h).elim
  · exact (h₃.not_gt h).elim
  · rw [hflip 4 3 rfl] at h
    exact (h₃.not_gt h).elim
  · rw [hflip 5 2 rfl] at h
    exact (h₂.not_gt h).elim
  · exact Or.inr Coeffs.conj_zeta.symm

private theorem eq_mul_of_norm_add_gt (hu : u ^ 7 = 1) (hv : v ^ 7 = 1)
    (hne : u ≠ v) (h : 1.25 < ‖u + v‖) : v = u * ζ ∨ v = u * conj ζ := by
  have hnorm := norm_eq_one_of_pow_eq_one hu (by decide)
  have hu₀ := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have h₁ : (v / u) ^ 7 = 1 := by rw [div_pow, hu, hv, div_one]
  have h₂ : v / u ≠ 1 := fun he ↦ hne ((div_eq_one_iff_eq hu₀).mp he).symm
  have h₃ : 1.25 < ‖1 + v / u‖ := by
    rwa [← div_self hu₀, ← add_div, norm_div, hnorm, div_one]
  simpa only [div_eq_iff hu₀, mul_comm u] using root_neighbor_of_norm_one_add_gt h₁ h₂ h₃

/-- Rotations of the offset which reach the opposite closed disk. -/
def crossingRotations (d x : ℂ) : Set ℂ :=
  {u | u ^ 7 = 1 ∧ dist (d + u * x) (-d) ≤ R}

private theorem rotation_mem_orbit (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hx : ‖x‖ = R) (hu : u ^ 7 = 1) : d + u * x ∈ orbit 7 7 R R (d + x) := by
  obtain ⟨k, _, rfl⟩ := (isPrimitiveRoot_factor (n := 7) (by decide)).eq_pow_of_pow_eq_one hu
  have hmem : d + x ∈ closedBall d R := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hx]
  have hrot := (reachableFrame_rotation_pow (n := 7) hd hmem k).eval_mem_orbit
  convert hrot using 1
  dsimp only
  ring

private theorem norm_add_gt_of_crossing (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hx : ‖x‖ = R) (h : (orbit 7 7 R R (d + x)).Infinite)
    (hu : u ∈ crossingRotations d x) (hv : v ∈ crossingRotations d x) :
    1.25 < ‖u + v‖ := by
  have hp {z : ℂ} (hz : z ∈ crossingRotations d x) : 1.02 < (-d * (z * x)).re := by
    have hnorm := norm_eq_one_of_pow_eq_one hz.1 (by decide)
    exact projection_gt hd (by rw [norm_mul, hnorm, one_mul, hx])
      (by rwa [orbit_eq_of_mem (rotation_mem_orbit hd hx hz.1)]) hz.2
  have hd' : ‖-d‖ = 1 := by rcases hd with rfl | rfl <;> simp [leftCenter, rightCenter]
  have hsum := add_lt_add (hp hu) (hp hv)
  rw [← add_re, ← mul_add, ← add_mul] at hsum
  have hlt := hsum.trans_le (re_le_norm _)
  rw [norm_mul, hd', one_mul, norm_mul, hx] at hlt
  by_contra! hle
  linarith only [hlt, mul_le_mul hle criticalRadius_le_closePair
    ((norm_nonneg _).trans hx.le) (by norm_num : (0 : ℝ) ≤ 1.25)]

/-- At most two seventh roots send an offset on the critical circle into
the opposite closed disk when its full physical orbit is infinite. -/
theorem encard_crossingRotations_le_two (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hx : ‖x‖ = R) (h : (orbit 7 7 R R (d + x)).Infinite) :
    (crossingRotations d x).encard ≤ 2 := by
  have hfin : (crossingRotations d x).Finite :=
    (nthRootsFinset 7 (1 : ℂ)).finite_toSet.subset fun _ hu ↦
      (mem_nthRootsFinset (by decide : 0 < 7) _).mpr hu.1
  suffices (crossingRotations d x).ncard ≤ 2 by
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast this
  by_contra! hcard
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := (two_lt_ncard_iff hfin).mp hcard
  have hv' := eq_mul_of_norm_add_gt hu.1 hv.1 huv (norm_add_gt_of_crossing hd hx h hu hv)
  have hw' := eq_mul_of_norm_add_gt hu.1 hw.1 huw (norm_add_gt_of_crossing hd hx h hu hw)
  have he : v + w = u * (ζ + conj ζ) := by
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
      first | contradiction | ring
  have hlt := norm_add_gt_of_crossing hd hx h hv hw
  rw [he, norm_mul, norm_eq_one_of_pow_eq_one hu.1 (by decide), one_mul] at hlt
  exact norm_zeta_add_conj_le.not_gt hlt

/-- At a limiting boundary vertex of any critical ray, at most two pulled-back
centers in the closed disk can be reached by a switch to the other label. -/
theorem encard_boundary_neighbors_le_two {a c : ℕ → ℂ} (h : IsSwitchRay 7 R p a c)
    (hx : ‖x‖ = R) (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hlim : (x, d) ∈ closure (range fun i ↦ (p - a i, c i))) :
    {z : ℂ | dist p z ≤ R ∧ ∃ u : ℂ, u ^ 7 = 1 ∧ u * (z - (p - x)) = -d - d}.encard ≤ 2 := by
  have hm : d + x ∈ closure (orbit 7 7 R R (c 0 + (p - a 0))) := by
    have hmap : MapsTo (fun t : ℂ × ℂ ↦ t.2 + t.1)
        (range fun i ↦ (p - a i, c i)) (orbit 7 7 R R (c 0 + (p - a 0))) := by
      rintro _ ⟨i, rfl⟩
      exact h.eval_mem_orbit i
    exact hmap.closure (continuous_snd.add continuous_fst) hlim
  have hinf := infinite_orbit_of_mem_closure_orbit h.infinite_orbit hm
  let F (u : ℂ) := p - x + (-d - d) / u
  refine (encard_le_encard (t := F '' crossingRotations d x) ?_).trans
    ((encard_image_le _ _).trans (encard_crossingRotations_le_two hd hx hinf))
  rintro z ⟨hz, u, hu, he⟩
  have hnorm := norm_eq_one_of_pow_eq_one hu (by decide)
  have hu₀ := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · have heq : d + u * x - -d = u * (p - z) := by linear_combination he
    rwa [dist_eq_norm, heq, norm_mul, hnorm, one_mul, ← dist_eq_norm]
  · unfold F
    rw [← he, mul_div_cancel_left₀ _ hu₀, add_sub_cancel]

private theorem lt_of_infinite_strictOrbit (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hy : y ∈ sphere d R) (h : (strictOrbit 7 R y).Infinite) : dist y (-d) < R := by
  by_contra! hge
  apply h
  apply (finite_singleton y).subset
  rintro z ⟨s, hs, hz⟩
  have hfixed {e : ℂ} (he : R ≤ dist y e) :
      MapsTo (diskRotation 7 e s) {y} {y} := by
    rintro _ (rfl : _ = y)
    exact diskRotation_of_notMem (fun hm ↦ (hs.trans_le he).not_ge (mem_closedBall.mp hm))
  have hboth : R ≤ dist y leftCenter ∧ R ≤ dist y rightCenter := by
    have hd' := (mem_sphere.mp hy).ge
    rcases hd with rfl | rfl
    · exact ⟨hd', by simpa [leftCenter, rightCenter] using hge⟩
    · exact ⟨by simpa [leftCenter, rightCenter] using hge, hd'⟩
  exact orbit_subset (mem_singleton y)
    (mem_preserving_of_mapsTo (by decide) (iterate_genA_self (by decide : 7 ≠ 0) s)
      (hfixed hboth.1))
    (mem_preserving_of_mapsTo (by decide) (iterate_genB_self (by decide : 7 ≠ 0) s)
      (hfixed hboth.2)) hz

/-- Boundary points of the full orbit whose strict orbits are infinite. -/
def infiniteBoundaryBranches (z : ℂ) : Set ℂ :=
  {y ∈ orbit 7 7 R R z ∩ diskBoundary R | (strictOrbit 7 R y).Infinite}

variable {a c : ℕ → ℂ} {V : ℂ} (h : IsSwitchRay 7 R p a c) (hV : ‖V‖ = 1)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
  {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport R Y S q)
  (htr : ¬ IsAlgebraic ℚ R) (j : ℕ)
  (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : 3 ≤ S.card)
  (hx : ‖x‖ = R) (hy : IsAlgebraic ℚ ((-x / V).im - Y))
  (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))

include h hV hf hs htr hY hcard hx hy hd

/-- At most two boundary points in the full orbit have infinite strict orbits. -/
theorem encard_infiniteBoundaryBranches_le_two :
    (infiniteBoundaryBranches (d + x)).encard ≤ 2 := by
  by_cases ho : (orbit 7 7 R R (d + x)).Infinite
  · refine (encard_le_encard (t := (fun u ↦ d + u * x) '' crossingRotations d x) ?_).trans
      ((encard_image_le _ _).trans (encard_crossingRotations_le_two hd hx ho))
    rintro y ⟨⟨hm, hb⟩, hi⟩
    obtain ⟨e, he, hy'⟩ := mem_diskBoundary_iff.mp hb
    obtain ⟨heq, u, hu, rfl⟩ :=
      (IsNormalizedWidthSupport.orbit_boundary_iff_of_isPrimePow_of_three_le_card
        (by decide) h hV hf hs htr j hY hcard hx hy
        (Nat.Prime.isPrimePow (by decide)) hd he).mp ⟨hm, hy'⟩
    subst e
    exact ⟨u, ⟨hu, (lt_of_infinite_strictOrbit hd hy' hi).le⟩, rfl⟩
  have hempty : infiniteBoundaryBranches (d + x) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨⟨hm, _⟩, hi⟩
    apply ho
    rw [← orbit_eq_of_mem hm]
    exact hi.mono (strictOrbit_subset_orbit _ _ _)
  simp [hempty]

/-- A strict split consists of exactly two such boundary points and their
strict orbits are disjoint. -/
theorem infiniteBoundaryBranches_eq_pair_of_strictSplit (hsplit : HasStrictSplit 7 R (d + x)) :
    ∃ y z, y ≠ z ∧ infiniteBoundaryBranches (d + x) = {y, z} ∧
      Disjoint (strictOrbit 7 R y) (strictOrbit 7 R z) := by
  obtain ⟨y, hy', z, hz, hiy, hiz, hdis⟩ := hsplit
  have hne : y ≠ z := by
    rintro rfl
    exact disjoint_left.mp hdis (mem_strictOrbit_self _ _ _) (mem_strictOrbit_self _ _ _)
  refine ⟨y, z, hne, Eq.symm ?_, hdis⟩
  apply ((finite_singleton z).insert y).eq_of_subset_of_encard_le
  · exact pair_subset_iff.mpr ⟨⟨hy', hiy⟩, ⟨hz, hiz⟩⟩
  · rw [encard_pair hne]
    exact encard_infiniteBoundaryBranches_le_two h hV hf hs htr j hY hcard hx hy hd

end TDCSG.Seven

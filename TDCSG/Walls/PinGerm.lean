/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PinGermBarrier
import TDCSG.CriticalRadius.Five.Chord

/-! # A circular level set of the fivefold seed threshold -/

@[expose] public section

namespace TDCSG.Walls.PinGerm

open Five CriticalRadius Set Metric
open scoped goldenRatio

variable {h : ℂ}

private theorem norm_rot (h : ℂ) : ‖zeta ^ 4 * h‖ = ‖h‖ := by
  rw [norm_mul, norm_pow, norm_zeta, one_pow, one_mul]

/-- Reachability between the moving endpoints has an attained sharp threshold. -/
theorem mem_orbit_iff (hh : ‖h‖ ≤ 1 / 1000) (r : ℝ) :
    y + h ∈ orbit 5 5 r r (zeta ^ 4 * h) ↔ ‖v + h‖ ≤ r := by
  constructor
  · intro hz
    by_contra! hr
    have hm : zeta ^ 4 * h ∈ orbit 5 5 r r (y + h) := by
      rw [orbit_eq_of_mem hz]
      exact mem_orbit_self _ _ _ _ _
    have ht := norm_ge_of_mem_strictOrbit hh ⟨r, hr, hm⟩
    rw [norm_rot] at ht
    linarith
  · intro hr
    have hm : zeta ^ 4 * h ∈ orbit 5 5 r r (y + h) := by
      rw [← applyWord_escapeWord hh hr]
      exact applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _)
    rw [orbit_eq_of_mem hm]
    exact mem_orbit_self _ _ _ _ _

/-- For strict moves the same threshold is excluded. -/
theorem mem_strictOrbit_iff (hh : ‖h‖ ≤ 1 / 1000) (r : ℝ) :
    y + h ∈ strictOrbit 5 r (zeta ^ 4 * h) ↔ ‖v + h‖ < r := by
  constructor
  · rintro ⟨s, hs, hz⟩
    exact ((mem_orbit_iff hh s).mp hz).trans_lt hs
  · intro hr
    exact ⟨_, hr, (mem_orbit_iff hh _).mpr le_rfl⟩

/-- Exact closed reachability from zero, in the target chart. -/
theorem pin_mem_orbit_iff (r : ℝ) :
    physical (targetPoint pin) ∈ orbit 5 5 r r 0 ↔ R ≤ r := by
  simpa only [y, add_zero, mul_zero, norm_v] using mem_orbit_iff (h := 0) (by norm_num) r

/-- Exact strict reachability from zero, in the target chart. -/
theorem pin_mem_strictOrbit_iff (r : ℝ) :
    physical (targetPoint pin) ∈ strictOrbit 5 r 0 ↔ R < r := by
  simpa only [y, add_zero, mul_zero, norm_v] using mem_strictOrbit_iff (h := 0) (by norm_num) r

/-- The prior photograph cannot contain this prescribed vertex at any depth. -/
theorem pin_notMem_training_orbit :
    EvenMarkers.physical pin ∉ orbit 5 5 EvenMarkers.radius EvenMarkers.radius 0 := by
  rw [← physical_targetPoint, pin_mem_orbit_iff]
  have hu : EvenMarkers.radius ≤ 9 / 4 := by
    rw [EvenMarkers.radius, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  linarith [R_bounds.1]

private theorem infinite_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit (infinite_orbit_zero le_rfl)⟩

/-- For every perturbed seed the closed orbit first becomes infinite at the
same radius that connects the two moving endpoints. -/
theorem infinite_orbit_iff (hh : ‖h‖ ≤ 1 / 1000) (r : ℝ) :
    (orbit 5 5 r r (y + h)).Infinite ↔ ‖v + h‖ ≤ r := by
  constructor
  · intro hi
    by_contra! hr
    exact hi ((strictOrbit_finite hh).subset fun _ hx ↦ ⟨r, hr, hx⟩)
  · intro hr
    rw [orbit_eq_of_mem ((mem_orbit_iff hh r).mpr hr)]
    have ht : √(3 + φ) ≤ 9 / 4 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
    have hs : √(3 + φ) + dist 0 (zeta ^ 4 * h) ≤ r := by
      rw [dist_zero_left, norm_rot]
      linarith [(threshold_bounds hh).1]
    exact Infinite.mono (orbit_mono 5 5 hs hs _) (infinite_orbit_add_dist
      (infinite_orbit_zero le_rfl) _)

/-- The strict orbit becomes infinite precisely above the critical cost. -/
theorem infinite_strictOrbit_iff (hh : ‖h‖ ≤ 1 / 1000) (r : ℝ) :
    (strictOrbit 5 r (y + h)).Infinite ↔ ‖v + h‖ < r := by
  constructor
  · intro hi
    by_contra! hr
    apply hi
    apply (strictOrbit_finite hh).subset
    rintro x ⟨s, hs, hx⟩
    exact ⟨s, hs.trans_le hr, hx⟩
  · intro hr
    exact Infinite.mono (fun _ hx ↦ ⟨_, hr, hx⟩) ((infinite_orbit_iff hh _).mpr le_rfl)

/-- The radius function on the full closed neighborhood of the prescribed vertex. -/
theorem seedThreshold_add (hh : ‖h‖ ≤ 1 / 1000) :
    seedThreshold 5 (y + h) = ‖v + h‖ := by
  apply le_antisymm
  · exact (infinite_orbit_iff_seedThreshold_le infinite_radii).mp
      ((infinite_orbit_iff hh _).mpr le_rfl)
  · exact (infinite_orbit_iff hh _).mp (infinite_orbit_seedThreshold infinite_radii _)

/-- At the contact itself the original left centre gives the entire local formula. -/
theorem seedThreshold_gate (hh : ‖h‖ ≤ 1 / 1000) :
    seedThreshold 5 (gate + h) = dist (gate + h) leftCenter := by
  let w := zeta ^ 4 * h
  have hw : ‖w‖ ≤ 1 / 1000 := (norm_rot h).trans_le hh
  have he : zeta * w = h := by
    rw [show w = zeta ^ 4 * h by rfl, ← mul_assoc, ← pow_succ', zeta_pow_five, one_mul]
  have hm : gate + zeta * w ∈ strictOrbit 5 (seedThreshold 5 (y + w)) (y + w) := by
    rw [seedThreshold_add hw]
    exact ((strictOrbit_contact_iff hw).mpr ⟨rfl, rfl⟩).1
  rw [← he, seedThreshold_eq_of_mem_strictOrbit infinite_radii hm, seedThreshold_add hw,
    dist_gate]

/-- In physical coordinates the threshold is distance to a single pulled-back centre. -/
theorem seedThreshold_eq_dist {z : ℂ} (hz : z ∈ closedBall y (1 / 1000)) :
    seedThreshold 5 z = dist z (y - v) := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have he := seedThreshold_add hz
  rw [show y + (z - y) = z by ring, show v + (z - y) = z - (y - v) by ring] at he
  rw [he, dist_eq_norm]

/-- Every level in the neighborhood is exactly the corresponding circular section. -/
theorem level_eq_sphere (r : ℝ) :
    closedBall y (1 / 1000) ∩ {z | seedThreshold 5 z = r} =
      closedBall y (1 / 1000) ∩ sphere (y - v) r := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_sphere]
  exact and_congr_right fun hz ↦ by rw [seedThreshold_eq_dist hz]

/-- The radii on the neighborhood fill the maximal interval allowed by the
one-Lipschitz bound, including both endpoints. -/
theorem image_seedThreshold :
    seedThreshold 5 '' closedBall y (1 / 1000) = Icc (R - 1 / 1000) (R + 1 / 1000) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have hd : dist y (y - v) = R := by rw [dist_eq_norm, sub_sub_cancel, norm_v]
    rw [seedThreshold_eq_dist hz, mem_Icc]
    constructor <;> linarith [dist_triangle_left y (y - v) z,
      dist_triangle z y (y - v), mem_closedBall.mp hz]
  · rintro r ⟨hl, hu⟩
    have hR : 0 < R := by linarith [R_bounds.1]
    have hr : 0 ≤ r := by linarith [R_bounds.1]
    let t := (r - R) / R
    have ht : t * R = r - R := div_mul_cancel₀ _ hR.ne'
    have hh : ‖t • v‖ ≤ 1 / 1000 := by
      rw [norm_smul, Real.norm_eq_abs, norm_v, ← abs_of_pos hR, ← abs_mul, ht, abs_le]
      constructor <;> linarith
    refine ⟨y + t • v, ?_, ?_⟩
    · rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    · rw [seedThreshold_add hh, show v + t • v = (1 + t) • v by rw [add_smul, one_smul],
        norm_smul, Real.norm_eq_abs, norm_v, ← abs_of_pos hR, ← abs_mul,
        show (1 + t) * R = r by linarith, abs_of_nonneg hr]

end TDCSG.Walls.PinGerm

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.OrbitMeter

open Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Walls.OrbitMeter

namespace TDCSG.OrbitMeterReview

local notation "R" => criticalRadius 5
local notation "S" => necklaceRadius 5
local notation "O" => orbit 5 5

-- The endpoint needs neither a strict orbit nor a labelled seed.
theorem diameter_recovery_at_first_radius : radiusOfDiameter (diam (closure (O R R 0))) = R := by
  rw [diam_closure]
  exact radiusOfDiameter_orbit five_critical_coexistence.1

theorem width_recovery_at_first_radius {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    radiusOfWidth L (width L (O R R 0)) = R :=
  radiusOfWidth_orbit five_critical_coexistence.1 hL

theorem first_orbit_thickens {s : ℝ} {y z : ℂ} (hs : R < s) (hy : (O s s y).Infinite)
    (hz : z ∈ closure (O R R 0)) : closedBall z (s - R) ⊆ derivedSet (O s s y) :=
  closure_orbit_thickening five_critical_coexistence.1 hy hs hz

theorem strict_window_empty_at_first_radius : strictSublevelClosure R = ∅ :=
  strictSublevelClosure_eq_empty_of_le le_rfl

-- The inverse applies to the two unlabelled sublevel shapes as well.
theorem sublevel_recoveries_agree {r : ℝ} (hr : R < r) :
    radiusOfDiameter (diam (strictSublevelClosure r)) =
      radiusOfDiameter (diam (closedSublevel r)) :=
  (radiusOfDiameter_strictSublevelClosure hr).trans (radiusOfDiameter_closedSublevel hr.le).symm

theorem necklace_window :
    strictSublevelClosure S = closedUnion S ∧
      diam (strictSublevelClosure S) = 2 * (S + 1) ∧
      6 < diam (strictSublevelClosure S) :=
  ⟨(strictSublevelClosure_eq_closedUnion_iff criticalRadius_five_lt_necklaceRadius).mpr le_rfl,
    diam_strictSublevelClosure_eq le_rfl,
    six_lt_diam_strictSublevelClosure criticalRadius_five_lt_necklaceRadius⟩

-- Exact supercritical examples attain all three comparison constants.
theorem sharp_orbit_growth {r s : ℝ} {x y : ℂ} (hr : S ≤ r) (hrs : r < s)
    (hx : (O r r x).Infinite) (hy : (O s s y).Infinite) {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    diam (O s s y) - diam (O r r x) = 2 * (s - r) ∧
    width L (O s s y) - width L (O r r x) = 2 * (s - r) ∧
    hausdorffDist (closure (O r r x)) (closure (O s s y)) = s - r := by
  constructor
  · rw [diam_orbit_eq hr hx, diam_orbit_eq (hr.trans hrs.le) hy]
    ring
  constructor
  · rw [width_orbit_eq hr hx hL, width_orbit_eq (hr.trans hrs.le) hy hL]
    ring
  · rw [hausdorffDist_closure]
    exact hausdorffDist_orbit_eq_of_necklaceRadius_le hr hrs.le hx hy

-- Without infinitude, even an entire eight-site orbit can be ambiguous.
theorem finite_necklace_ambiguity : ∃ s : ℝ, R < s ∧ s < S ∧
    O R R (necklacePoint 5) = O s s (necklacePoint 5) ∧
    (O R R (necklacePoint 5)).ncard = 8 := by
  obtain ⟨s, hrs, hsS⟩ := exists_between criticalRadius_five_lt_necklaceRadius
  have hR : (Real.cos (Real.pi / (5 : ℕ)))⁻¹ ≤ R := by
    rw [necklace_inner_five, criticalRadius_five, Real.goldenRatio]
    exact (Real.lt_sqrt_of_sq_lt (by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5])).le
  have h1 := necklace_orbit le_rfl hR criticalRadius_five_lt_necklaceRadius
  have h2 := necklace_orbit le_rfl (hR.trans hrs.le) hsS
  exact ⟨s, hrs, hsS, h1.1.trans h2.1.symm, by simpa using h1.2.1⟩

-- Any prescribed sample size can occur at both radii with the same seed.
theorem finite_subcloud_ambiguity {s : ℝ} (hs : R < s) (n : ℕ) :
    ∃ C : Finset ℂ, (C : Set ℂ) ⊆ O R R 0 ∧ (C : Set ℂ) ⊆ O s s 0 ∧ C.card = n :=
  exists_common_finset_of_orbit five_critical_coexistence.1 hs.le n

-- A degenerate direction discards the radius.
theorem zero_functional_ambiguity {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) : width 0 (O r r x) = width 0 (O s s y) := by
  have himage {A : Set ℂ} (hA : A.Nonempty) : (0 : ℂ →L[ℝ] ℝ) '' A = {0} := by
    obtain ⟨a, ha⟩ := hA
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp
    · intro ht
      exact ⟨a, ha, by simpa using (mem_singleton_iff.mp ht).symm⟩
  rw [width, width, himage hx.nonempty, himage hy.nonempty]

#print axioms closure_orbit_thickening
#print axioms diam_orbit_add_le
#print axioms width_orbit_add_le
#print axioms radius_bounds_of_orbit_diam
#print axioms radius_bounds_of_orbit_width
#print axioms radiusOfDiameter_orbit
#print axioms radiusOfWidth_orbit
#print axioms radius_dist_le_of_closedSublevel_diam
#print axioms radius_dist_le_of_strictSublevelClosure_diam
#print axioms radius_dist_le_hausdorffDist_orbit
#print axioms strictSublevelClosure_eq_closedUnion_iff
#print axioms neg_image_strictSublevelClosure
#print axioms six_lt_diam_strictSublevelClosure
#print axioms width_orbit_eq
#print axioms hausdorffDist_orbit_eq_of_necklaceRadius_le
#print axioms diam_sample_bounds
#print axioms radiusOfDiameter_sample_bounds
#print axioms radius_dist_le_of_diam_interval
#print axioms radius_dist_le_of_noisy_diam
#print axioms exists_common_finset_of_orbit

end TDCSG.OrbitMeterReview

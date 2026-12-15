/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.StarTriangle
import TDCSG.Walls.StarModelControls

open Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel TDCSG.Walls.StarModel.StarTriangle
open scoped goldenRatio

namespace TDCSG.StarTriangleReview

local notation "T" => seedThreshold 5

-- The displayed seed has an infinite orbit at the claimed price and
-- a finite orbit at every lower radius.
theorem first_orbit (s : ℝ) :
    (orbit 5 5 s s seed).Infinite ↔ (18 + φ) / 4 ≤ s := by
  rw [infinite_orbit_iff_seedThreshold_le five_radii, threshold_seed, radius]

-- The square passes the field test and fails the integrality test.
theorem arithmetic_gap :
    (radius : ℂ) ^ 2 ∈ cyclotomicField 5 ∧ ¬ IsIntegral ℤ ((radius : ℂ) ^ 2) := by
  obtain ⟨hsq, -, -⟩ := placement_field critical_lt_radius triangle_finite
    triangle_minimum ((placement_iff seed).mpr rfl)
  exact ⟨hsq, not_integral_sq⟩

-- The same pattern has bounded gaps in every eligible chart at any enlargement.
theorem above {s : ℝ} (hs : radius < s) {x : ℂ} (hx : T x ≤ s) (i : Fin 5) :
    RelativelyDense (labelOccurrences triangle (sample x i s)) :=
  relativelyDense_labelOccurrences (critical_lt_radius.trans hs) hx i
    triangle_finite triangle_weights triangle_minimum.1 hs

-- This one sample has a unique triple that is absent from all five charts
-- of another seed. Every occupied pair from it transfers with bounded gaps.
theorem triple_separates :
    labelOccurrences triangle (sample seed 0 radius) = {0} ∧
      ∃ x : ℂ, T x < radius ∧ ∀ i, IsRepetitive (sample x i radius) ∧
        labelOccurrences triangle (sample x i radius) = ∅ ∧
        ∀ u ∈ sample seed 0 radius, ∀ v ∈ sample seed 0 radius,
          RelativelyDense {t | u + t ∈ sample x i radius ∧ v + t ∈ sample x i radius} := by
  obtain ⟨x, hx, hr⟩ := exists_uniform_repetitive critical_lt_radius
  refine ⟨unique_occurrence, x, hx, fun i ↦ ⟨hr _ le_rfl i, ?_, fun _ hu _ hv ↦
    pair_recurrence necklace_lt_radius not_integral_sq threshold_seed.le hx.le i hu hv⟩⟩
  apply not_nonempty_iff_eq_empty.mp
  intro h
  exact not_repetitive_of_finite_labelOccurrences triangle_finite h
    (finite_labelOccurrences critical_lt_radius hx.le i triangle_finite
      ⟨0, by simp [triangle]⟩ triangle_weights triangle_minimum) (hr _ le_rfl i)

-- Every proper subset of the triple admits a cheaper placement.
theorem proper_subset_cheaper {A : Set Label} (h : A ⊂ triangle) :
    ∃ s ∈ placementRadii A, s < radius := by
  have hp := (placement_iff seed).mpr rfl
  have hm : radius ∈ placementRadii A := ⟨seed, fun a ha ↦ hp a (h.1 ha)⟩
  by_contra! hs
  have hmin : IsLeast (placementRadii A) radius := ⟨hm, fun s h ↦ hs s h⟩
  have hle := three_le_ncard_of_not_integral necklace_lt_radius not_integral_sq
    (triangle_finite.subset h.1) hmin
  have hlt := ncard_lt_ncard h triangle_finite
  rw [triangle_ncard] at hlt
  exact hlt.not_ge hle

-- Pair obstructions persist arbitrarily close on both sides of this price.
theorem pairs_near {s t : ℝ} (hs : criticalRadius 5 ≤ s) (hl : s < radius)
    (hu : radius < t) :
    (∃ a : Label, ∃ p ∈ Ioo s radius, PairPrice a p) ∧
      ∃ b : Label, ∃ q ∈ Ioo radius t, PairPrice b q := by
  obtain ⟨p, hp, _, -, -, a, -, -, ha, -⟩ := exceptional_pair_between hs hl
  obtain ⟨q, hq, _, -, -, b, -, -, hb, -⟩ :=
    exceptional_pair_between critical_lt_radius.le hu
  exact ⟨⟨a, p, hp, ha⟩, b, q, hq, hb⟩

#print axioms PairPrice.norm_eq
#print axioms PairPrice.integral_sq
#print axioms two_site_placement
#print axioms three_le_ncard_of_not_integral
#print axioms pair_recurrence
#print axioms side_re
#print axioms side_im_sq
#print axioms upper_disp
#print axioms lower_disp
#print axioms triangle_weights
#print axioms triangle_finite
#print axioms triangle_ncard
#print axioms radius_bounds
#print axioms necklace_lt_radius
#print axioms critical_lt_radius
#print axioms placement_iff
#print axioms threshold_seed
#print axioms triangle_minimum
#print axioms radius_sq
#print axioms not_integral_sq
#print axioms no_pair
#print axioms least_size
#print axioms unique_occurrence
#print axioms exceptional
#print axioms pair_gap
#print axioms first_orbit
#print axioms arithmetic_gap
#print axioms above
#print axioms triple_separates
#print axioms proper_subset_cheaper
#print axioms pairs_near

end TDCSG.StarTriangleReview

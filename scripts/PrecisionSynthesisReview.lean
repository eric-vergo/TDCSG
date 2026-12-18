/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/

import TDCSG

/-! # Downstream tests for fivefold precision synthesis -/

open Set Metric MeasureTheory TDCSG TDCSG.CriticalRadius TDCSG.ThinWall
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance
open scoped ENNReal

namespace TDCSGReview.PrecisionSynthesis

local notation "R" => criticalRadius 5
local notation "r₁" => (R + 1)
local notation "O₁" => orbit 5 5 r₁ r₁ (0 : ℂ)
local notation "B₁" => ENNReal.ofReal (1800 * (r₁ + 1) ^ 2 + 1)
local notation "ε₁" => Real.sin (Real.pi / 8)

private theorem onset_lt : R < r₁ := lt_add_of_pos_right R one_pos

private theorem zero_orbit_infinite : (O₁).Infinite :=
  Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 onset_lt.le onset_lt.le 0)

/-- An infinite, countable family of overlapping orbit requests has positive, finite cost. -/
theorem overlapping_family_cost : 0 < cost r₁ O₁ ∧ cost r₁ O₁ < B₁ := by
  have hr : 0 ≤ r₁ := by rw [criticalRadius_five]; positivity
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, (cost_le_quadratic hr (Supercritical.orbit_countable ..)).trans_lt ?_⟩
  · intro h
    exact zero_orbit_infinite ((cost_eq_zero_iff onset_lt).mp h 0 (mem_orbit_self ..))
  · exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ one_pos)

/-- One compact wall serves the entire infinite family. The menu can have any
positive size and one finite component supplies both it and a positive-clearance code. -/
theorem simultaneous_finite_component :
    ∃ D : Set ℂ, IsCompact D ∧ μH[1] D < B₁ ∧ Suppresses r₁ O₁ D ∧
      ∀ x ∈ O₁, ∀ m : ℕ, 0 < m →
        ∃ a ∈ orbit 5 5 r₁ r₁ x ∩ ball 0 1, a ∉ D ∧ (component 5 r₁ D a).Finite ∧
          Bank (component 5 r₁ D a ∩ ball 0 1) m ∧
          FitsWith (component 5 r₁ D a ∩ ball 0 1) 4 2 (ε₁ / 2) := by
  obtain ⟨D, hc, hl, hs, h⟩ := (cost_lt_iff onset_lt).mp overlapping_family_cost.2
  have hsin : 0 < ε₁ := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  refine ⟨D, hc, hl, hs, fun x hx m hm ↦ ?_⟩
  have hi : (orbit 5 5 r₁ r₁ x).Infinite :=
    (orbit_eq_of_mem hx).symm ▸ zero_orbit_infinite
  obtain ⟨a, ha, hd, hf, hmenu, hcode⟩ :=
    (h x hx hi m hm 2 le_rfl 1 one_pos (by linarith) (ε₁ / 2)
      (half_pos hsin)).mpr (by norm_num)
  exact ⟨a, ha, hd, hf, hmenu, hcode⟩

/-- The crop rules out equality at the angular cutoff, even at arbitrary
width and without any censor. -/
theorem cutoff_excluded_at_every_width (S : Set ℂ) (hS : S ⊆ ball 0 1) (m : ℕ) :
    ¬ FitsWith S m 2 ε₁ := by
  intro hf
  have hsin : 0 < ε₁ := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have h := hf.lt (hS.trans ball_subset_closedBall) one_pos hsin le_rfl
  norm_num at h

/-- Suppression and unbounded finite sizes hold together in the same open crop.
The witness may depend on the requested size. -/
theorem no_uniform_bound_under_suppression :
    ∃ D : Set ℂ, IsCompact D ∧ μH[1] D < B₁ ∧
      ∀ n : ℕ, ∃ a ∈ O₁ ∩ ball 0 1, a ∉ D ∧ (component 5 r₁ D a).Finite ∧
        ↑n < (component 5 r₁ D a ∩ ball 0 1).encard := by
  obtain ⟨D, hc, hl, hs, -⟩ := simultaneous_finite_component
  refine ⟨D, hc, hl, fun n ↦ ?_⟩
  obtain ⟨a, ha, hd, hn⟩ := unbounded_of_length_ne_top onset_lt zero_orbit_infinite
    hc.isClosed (hl.trans_le le_top).ne one_pos n
  exact ⟨a, ha, hd, (suppresses_iff.mp hs) 0 (mem_orbit_self ..) a ha.1, hn⟩

/-- Even the bounded open disk of radius one already has infinite cost at
one unit above onset. All its seeds have infinite closed orbits. -/
theorem central_family_has_infinite_cost : cost r₁ (ball (0 : ℂ) 1) = ∞ := by
  apply cost_eq_top_of_dimH
  have hsub : ball (0 : ℂ) 1 ⊆ {x | (orbit 5 5 r₁ r₁ x).Infinite} := by
    intro x hx
    apply (infinite_orbit_iff_seedThreshold_le
      ⟨r₁, infinite_GG_of_infinite_orbit zero_orbit_infinite⟩).mpr
    have h := infinite_orbit_add_dist Supercritical.five_critical_coexistence.1 x
    rw [dist_comm (0 : ℂ)] at h
    exact ((infinite_orbit_iff_seedThreshold_le
      ⟨r₁, infinite_GG_of_infinite_orbit zero_orbit_infinite⟩).mp h).trans
      (add_le_add_right (mem_ball.mp hx).le R)
  rw [inter_eq_left.mpr hsub, Real.dimH_of_nonempty_interior
    (by rw [isOpen_ball.interior_eq]; exact nonempty_ball.mpr one_pos),
    Complex.finrank_real_complex]
  norm_num

#print axioms overlapping_family_cost
#print axioms simultaneous_finite_component
#print axioms cutoff_excluded_at_every_width
#print axioms no_uniform_bound_under_suppression
#print axioms central_family_has_infinite_cost

end TDCSGReview.PrecisionSynthesis

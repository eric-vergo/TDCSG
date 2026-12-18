/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Public checks for capacity after forbidden sites -/

open Set TDCSG TDCSG.ThinWall TDCSG.CriticalRadius
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace WallCapacityChecks

local notation "R" => criticalRadius 5

/-- A component on a line, with at most three exceptions, contains at most twenty sites. -/
theorem three_exceptions {D : Set ℂ} {r : ℝ} {x : ℂ} {L : ℂ × ℂ}
    (h : (component 3 r D x \ realAffineLine L).encard ≤ 3) :
    (component 3 r D x).encard ≤ 20 := by
  exact (component_encard_le (by decide : 3 ≤ 3) L).trans
    ((add_le_add (mul_le_mul_right h 5) le_rfl).trans (by norm_num))

/-- At onset, removing the original seed leaves a single neighboring anchor
supporting every dimension at its minimal register width. -/
theorem critical_neighbor :
    ∃ l : Letter, let a := l.perm 5 R 0
                  a ≠ 0 ∧ ∀ k ≥ 2, ∀ m, Fits (component 5 R {0} a) m k ↔ 2 * k ≤ m := by
  obtain ⟨a, _, he, hu⟩ := exists_unlimited_of_finite (by decide)
    Supercritical.five_critical_coexistence.1 (finite_singleton 0)
  have ha : a ≠ 0 := by
    obtain ⟨_, w, hw, -⟩ := hu.infinite.nonempty
    exact hw.start
  obtain ⟨l, z, hz, rfl⟩ := he.resolve_left ha
  obtain rfl : z = 0 := hz
  exact ⟨l, ha, fun _ hk _ ↦ component_fits_iff (by decide) hu.infinite hk⟩

/-- For each infinite fivefold orbit a countably infinite nowhere dense censor
can spare any prescribed finite set and suppress all unlimited components. -/
theorem countable_threshold {F : Set ℂ} (hf : F.Finite) {x : ℂ} {r : ℝ}
    (hi : (orbit 5 5 r r x).Infinite) :
    ∃ D : Set ℂ, D.Countable ∧ D.Infinite ∧ IsNowhereDense D ∧ Disjoint D F ∧
      ∀ a ∈ orbit 5 5 r r x, ¬ Unlimited (component 5 r D a) := by
  obtain ⟨D, hd, hn, hs, hw⟩ := exists_countable_wall (countable_singleton x) hf
  have hb : ∀ a ∈ orbit 5 5 r r x, ¬ Unlimited (component 5 r D a) :=
    (finite_components_iff (by decide)).mp fun a ha ↦
      (hw x rfl r a ha).subset (subset_iUnion (fun s ↦ component 5 s D a) r)
  refine ⟨D, hd, ?_, hn, hs, hb⟩
  intro h
  obtain ⟨a, ha, _, hu⟩ := exists_unlimited_of_finite (by decide) hi h
  exact hb a ha hu

/-- Admissible censors coincide even when a budget or protection test is imposed. -/
theorem same_censors (P : Set ℂ → Prop) (x : ℂ) (r : ℝ) :
    {D : Set ℂ | P D ∧ ∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite} =
    {D : Set ℂ | P D ∧ ∀ a ∈ orbit 5 5 r r x, ¬ Unlimited (component 5 r D a)} := by
  ext D
  exact and_congr_right fun _ ↦ finite_components_iff (by decide)

#print axioms exists_last_step
#print axioms line_step_subsingleton
#print axioms component_encard_le
#print axioms component_infinite_iff_unlimited
#print axioms component_fits_iff
#print axioms finite_components_iff
#print axioms exists_unlimited_after_finite
#print axioms component_empty
#print axioms exists_unlimited_of_finite
#print axioms three_exceptions
#print axioms critical_neighbor
#print axioms countable_threshold
#print axioms same_censors

end WallCapacityChecks

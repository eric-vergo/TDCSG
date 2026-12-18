/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ThinWallBasic
public import TDCSG.Walls.OrbitMeterBase
public import Mathlib.Topology.Baire.BaireMeasurable
import TDCSG.Continuation.Attainment

/-! # Residually many seeds avoid a meagre censor for every radius -/

@[expose] public noncomputable section

open Set Filter Metric TDCSG.Family TDCSG.CriticalRadius TDCSG.Continuation
open TDCSG.Walls.OrbitMeter

namespace TDCSG.ThinWall

private instance : Finite Letter := by
  apply finite_univ_iff.mp
  have h : (univ : Set Letter) = {.a, .aInv, .b, .bInv} := by
    ext l
    cases l <;> simp
  rw [h]
  simp

private lemma meagre_word {D : Set ℂ} (hD : IsMeagre D) (n : ℕ) (w : List Letter) :
    IsMeagre (globalWord n w ⁻¹' D) := by
  have hi (v : List Letter) : Isometry (globalWord n v) := by
    rw [← run_disks]
    exact (disks n).isometry_run v
  let e : ℂ ≃ₜ ℂ :=
    { toFun := globalWord n w
      invFun := globalWord n (w.reverse.map inverseLetter)
      left_inv := globalWord_reverse_inverse n w
      right_inv := Function.LeftInverse.rightInverse_of_injective
        (globalWord_reverse_inverse n w) (hi _).injective
      continuous_toFun := (hi _).continuous
      continuous_invFun := (hi _).continuous }
  exact hD.preimage_of_isOpenMap e.continuous e.isOpenMap

/-- The union over the uncountable radius parameter still consists of countably
many endpoints per seed, as every idle letter can be discarded. -/
theorem countable_saturation {S : Set ℂ} (hS : S.Countable) :
    (⋃ x ∈ S, ⋃ r : ℝ, orbit 5 5 r r x).Countable := by
  refine hS.biUnion fun x _ ↦ (countable_range (fun w ↦ globalWord 5 w x)).mono ?_
  intro y hy
  obtain ⟨r, hr⟩ := mem_iUnion.mp hy
  obtain ⟨_, ⟨w, rfl, -⟩, he⟩ := (mem_orbit_iff_active (by decide)).mp hr
  exact ⟨w, he⟩

/-- No meagre forbidden set catches even one point of a generic orbit.
The same residual set works for every positive order and every radius. -/
theorem residual_uncut {D : Set ℂ} (hD : IsMeagre D) :
    ∀ᶠ x in residual ℂ, ∀ n : ℕ, n ≠ 0 → ∀ r : ℝ, component n r D x = orbit n n r r x := by
  have hm : IsMeagre (⋃ n : ℕ, ⋃ w, globalWord n w ⁻¹' D) :=
    isMeagre_iUnion fun n ↦ isMeagre_iUnion (meagre_word hD n)
  filter_upwards [show (⋃ n : ℕ, ⋃ w, globalWord n w ⁻¹' D)ᶜ ∈ residual ℂ from hm] with x hx
  intro n hn r
  refine Subset.antisymm (component_subset.trans sdiff_subset) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨w, hw⟩ := exists_applyWord_eq hg
  refine ⟨w, fun u _ hu ↦ hx ?_, hw _⟩
  obtain ⟨_, ⟨v, rfl, -⟩, hv⟩ := (mem_orbit_iff_active hn).mp
    (applyWord_mem_orbit u (mem_orbit_self n n r r x))
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨v, by rw [mem_preimage, hv]; exact hu⟩⟩

/-- Arbitrarily near zero one can keep a whole infinite orbit, dense in the
central ball guaranteed above onset. -/
theorem exists_uncut {D : Set ℂ} (hD : IsMeagre D) {r ρ : ℝ}
    (hr : criticalRadius 5 < r) (hρ : 0 < ρ) :
    ∃ x ∈ ball (0 : ℂ) ρ, component 5 r D x = orbit 5 5 r r x ∧
      (orbit 5 5 r r x).Infinite ∧
      closedBall (0 : ℂ) (r - criticalRadius 5) ⊆ closure (orbit 5 5 r r x) := by
  obtain ⟨x, hx, hd⟩ := (dense_of_mem_residual (residual_uncut hD)).exists_dist_lt 0
    (lt_min hρ (sub_pos.mpr hr))
  rw [dist_comm, lt_min_iff] at hd
  have hball := closedBall_subset_strictSublevelClosure hr (zero_mem_closedSublevel le_rfl)
  have hi : (orbit 5 5 r r x).Infinite :=
    (infinite_orbit_iff_seedThreshold_le
      ⟨_, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩).mpr
      (strictSublevelClosure_subset_closedSublevel r (hball (mem_closedBall.mpr hd.2.le)))
  exact ⟨x, hd.1, hx 5 (by decide) r, hi,
    hball.trans (strictSublevelClosure_subset_closure_orbit hi)⟩

end TDCSG.ThinWall

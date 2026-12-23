/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Testing one surviving component across all central crops -/

open Set Metric Real MeasureTheory TDCSG TDCSG.CriticalRadius TDCSG.ThinWall
open TDCSG.Walls.OrbitMeter TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open Clearance

namespace LineSafeChecks

local notation "R" => criticalRadius 5
local notation "r₀" => criticalRadius 5 + 1

private theorem above : R < r₀ := lt_add_one _

private theorem infinite_zero : (orbit 5 5 r₀ r₀ 0).Infinite :=
  Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 above.le above.le 0)

/-- Even deleting zero itself leaves one anchor for the exact bank and width
tests in every crop, including crops too small to contain that anchor. -/
theorem punctured (δ : ℝ) (hδ : 0 < δ) :
    ∃ a ∈ orbit 5 5 r₀ r₀ 0 ∩ ball 0 δ, a ≠ 0 ∧
      ∀ ρ > 0, (∀ m, 0 < m → Bank (component 5 r₀ {0} a ∩ ball 0 ρ) m) ∧
        (∀ k : ℕ, 2 ≤ k → ∀ m, Fits (component 5 r₀ {0} a ∩ ball 0 ρ) m k ↔ 2 * k ≤ m) ∧
        (ρ ≤ 1 → closure (component 5 r₀ {0} a ∩ ball 0 ρ) = closedBall 0 ρ) := by
  obtain ⟨a, ha, hD, hm, hall⟩ := all_crops_of_countable above hδ infinite_zero
    isClosed_singleton (countable_singleton (0 : ℂ))
  refine ⟨a, ha, hD, fun ρ hρ ↦ ?_⟩
  have hu := (hall ρ hρ).1
  exact ⟨unlimited_iff_banks.mp hu, fun _ hk _ ↦ hu.fits_iff hk,
    fun hb ↦ (dense_crop above hρ hm).2 (by simpa)⟩

/-- Sharpness and attainability below the bound refer to the very same component. -/
theorem sharp {D : Set ℂ} (hc : IsClosed D) (hd : μH[1] D = 0) :
    ∃ a ∈ orbit 5 5 r₀ r₀ 0, a ∉ D ∧ closedBall (0 : ℂ) 1 ⊆ closure (component 5 r₀ D a) ∧
      (∀ ε, 0 < ε → ε < sin (π / 8) → FitsWith (component 5 r₀ D a ∩ ball 0 1) 4 2 ε) ∧
      ¬ ∃ m, FitsWith (component 5 r₀ D a ∩ ball 0 1) m 2 (sin (π / 8)) := by
  obtain ⟨a, ha, had, hm, hall⟩ := all_crops_of_null above one_pos infinite_zero hc hd
  have h := (hall 1 one_pos).2 (by simp) 2 le_rfl
  refine ⟨a, ha.1, had, ?_, fun ε he hlt ↦ (h ε he).1.mpr ?_, ?_⟩
  · simpa using (closedBall_subset_strictSublevelClosure above
      (zero_mem_closedSublevel le_rfl)).trans hm
  · norm_num at hlt ⊢
    exact hlt
  · have hs : 0 < sin (π / 8) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    rw [(h _ hs).2]
    norm_num

/-- Countability without closedness even allows total deletion. -/
theorem remove_orbit :
    let D := orbit 5 5 r₀ r₀ 0
    D.Countable ∧ ThinHeights D ∧ ¬ IsClosed D ∧ ∀ a ∈ D, component 5 r₀ D a = ∅ := by
  let D := orbit 5 5 r₀ r₀ 0
  have hD : D.Countable := Supercritical.orbit_countable _ _ _ _ _
  refine ⟨hD, thinHeights_of_countable hD, fun hc ↦ ?_, fun _ ha ↦
    eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h, _⟩ ↦ h.start ha⟩
  obtain ⟨_, ha, h, _⟩ := all_crops_of_countable above one_pos infinite_zero hc hD
  exact h ha.1

#print axioms badShift_closed
#print axioms chord_subset
#print axioms spread
#print axioms safeShifts_dense_component
#print axioms dense_anchor
#print axioms all_crops
#print axioms all_crops_of_null
#print axioms all_crops_of_countable
#print axioms punctured
#print axioms sharp
#print axioms remove_orbit

end LineSafeChecks

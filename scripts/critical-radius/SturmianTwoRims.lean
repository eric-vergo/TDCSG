/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SturmianTwoRimsMixed

/-!
# Testing the two-contact construction

Run `lake env lean scripts/critical-radius/SturmianTwoRims.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Continuation
open TDCSG.Suspension TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling

namespace SturmianTwoRimsChecks

/-- At five, the same pair at the same minimum admits both a two-contact
track and a track with no contacts. -/
theorem five (B : ℝ) :
    ∃ (w : Bool → List Letter) (R : ℝ) (z y : ℕ → ℂ), B < R ∧ IsAlgebraic ℚ R ∧
      (∀ x r, R ≤ r ↔ ∃ u, Tracks 5 r w (bit alpha x) u) ∧
      Tracks 5 R w (bit alpha (1 - alpha)) z ∧
      (∀ i, wordCost 5 (w (bit alpha (1 - alpha) i)) (z i) = R ↔ i ≤ 1) ∧
      Tracks 5 R w (bit alpha alpha) y ∧
      ∀ i, wordCost 5 (w (bit alpha alpha i)) (y i) < R := by
  obtain ⟨h, w, hh, hw⟩ := spell_pair (n := 5) (by decide) alpha_mem_Ioo.1
    ((alpha_mem_iff (by decide)).mpr (by decide))
  obtain ⟨k, R, hB, hR, _, _, hl, c, _, H, he⟩ :=
    Seam.two_rims hw (by decide) alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh B
  obtain ⟨y, hy, hs, _⟩ := H.rephase_strict (by decide) alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2
  exact ⟨Seam.pair w k, R, _, y, hB, hR, hl, H, he, hy, hs⟩

/-- At orders three and five the signed totals stay zero. After the two
contacts the trajectory still has no uniform clearance. -/
theorem mixed (B : ℝ) :
    ∃ (w : Bool → Word) (R : ℝ) (z : ℕ → ℂ), B < R ∧ (∀ b, turns (w b) = 0) ∧
      (R : ℂ) ^ 2 ∈ cyclotomicField 15 ∧ MixedTracks 3 5 R w (bit alpha (1 - alpha)) z ∧
      (∀ i, (¬ ∃ s < R, Active 3 5 s (w (bit alpha (1 - alpha) i)) (z i)) ↔ i ≤ 1) ∧
      ∀ s < R, ∃ i ≥ 2, ¬ Active 3 5 s (w (bit alpha (1 - alpha) i)) (z i) := by
  have hN : Nat.lcm 3 5 ≠ 0 := by decide
  obtain ⟨h, w, hh, ht, hw⟩ := spell_mixed_pair (m := 3) (n := 5) (by decide) (by decide)
    alpha_mem_Ioo.1 ((alpha_mem_iff hN).mpr (by decide))
  obtain ⟨v, _, hv, R, hB, _, hs, hl, c, _, H, he⟩ :=
    unbounded_mixed_two_rims hN alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh hw B
  refine ⟨v, R, _, hB, fun b ↦ (hv b).trans (ht b), hs, H, he, fun s hlt ↦ ?_⟩
  exact H.no_clearance hN alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2
    (fun r hr ↦ (hl _ r).mpr ⟨_, hr⟩) 2 hlt

#print axioms convexOn_selectedCost
#print axioms Seam.global_pair
#print axioms Seam.selectedCost_pair
#print axioms Seam.path_lower
#print axioms Seam.two_rims
#print axioms unbounded_two_rims
#print axioms unbounded_mixed_two_rims
#print axioms five
#print axioms mixed

end SturmianTwoRimsChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SturmianStrictMixed
import TDCSG.CriticalRadius.SturmianPlacementMenu

/-!
# Strict orbits at attained mechanical minima

Run `lake env lean scripts/critical-radius/SturmianStrict.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Continuation
open TDCSG.Suspension TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling
open TDCSG.CriticalRadius.OrbitDimension

namespace SturmianStrictChecks

/-- Every selected word is strict at the attained minimum. Even a late tail
fails every common lower radius. -/
theorem five : ∃ (w : Bool → List Letter) (R : ℝ) (z : ℕ → ℂ),
    IsAlgebraic ℚ R ∧ Tracks 5 R w (bit alpha alpha) z ∧
    (strictOrbit 5 R (z 0)).Infinite ∧
    (∀ i, wordCost 5 (w (bit alpha alpha i)) (z i) < R) ∧
    ∀ N : ℕ, ∀ s < R, ∃ i ≥ N, s < wordCost 5 (w (bit alpha alpha i)) (z i) := by
  obtain ⟨h, w, hh, hw⟩ := spell_pair (n := 5) (by decide) alpha_mem_Ioo.1
    ((alpha_mem_iff (by decide)).mpr (by decide))
  obtain ⟨c, _, R, hR, _, he, _, ht⟩ := minimum_tracks (by decide) alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh hw
  have hr : 0 ≤ R := by
    rw [← he]
    exact le_max_of_le_left (le_max_of_le_left (wordCost_nonneg _ _ _))
  obtain ⟨y, hy⟩ := (ht (1 - alpha) R hr).mp le_rfl
  obtain ⟨z, hz, hs, hi⟩ :=
    hy.rephase_strict (by decide) alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2
  have hmin (s) (H : Tracks 5 s w (bit alpha alpha) z) : R ≤ s :=
    (ht _ _ H.pos.le).mpr ⟨z, H⟩
  exact ⟨w, R, z, hR, hz, hi, hs, fun N s hlt ↦ hz.no_clearance (by decide)
    alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hmin N hlt⟩

/-- The smaller radii use the original orders three and five. -/
theorem mixed : ∃ (w : Bool → Word) (R : ℝ) (z : ℕ → ℂ),
    (∀ b, turns (w b) = 0) ∧ MixedTracks 3 5 R w (bit alpha alpha) z ∧
    (openOrbit 3 5 R R (z 0)).Infinite ∧
    (∀ i, ∃ s < R, Active 3 5 s (w (bit alpha alpha i)) (z i)) ∧
    ∀ N : ℕ, ∀ s < R, ∃ i ≥ N, ¬ Active 3 5 s (w (bit alpha alpha i)) (z i) := by
  have hN : Nat.lcm 3 5 ≠ 0 := by decide
  obtain ⟨h, w, hh, ht, hw⟩ := spell_mixed_pair (m := 3) (n := 5) (by decide) (by decide)
    alpha_mem_Ioo.1 ((alpha_mem_iff hN).mpr (by decide))
  obtain ⟨c, _, R, _, _, H, hopt⟩ :=
    minimum_mixedTracks hN alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hh hw
  obtain ⟨z, hz, hs, hi⟩ := (H 0).rephase_strict hN alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2
  have hmin (s) (h : MixedTracks 3 5 s w (bit alpha alpha) z) : R ≤ s := by
    choose v he hv using fun b ↦ expand_mixed hN (w b)
    have valid (i) := (hv _ _ _).mpr (h.1 i)
    have h' : Tracks (Nat.lcm 3 5) s v (bit alpha alpha) z := by
      refine ⟨valid, fun i ↦ ?_, h.2.2⟩
      rw [h.2.1, IntervalWalk.applyWord_eq_globalWord_of_valid (valid i), he]
    exact (hopt _ _ h'.pos.le).mpr ⟨z, h⟩
  exact ⟨w, R, z, ht, hz, hi, hs, fun N s hlt ↦ hz.no_clearance hN
    alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hmin N hlt⟩

#print axioms Tracks.pos
#print axioms Tracks.contact_phase
#print axioms Tracks.contacts
#print axioms Tracks.strict_at_slope
#print axioms Tracks.mem_strictOrbit
#print axioms Tracks.rephase_strict
#print axioms Tracks.of_tail_bound
#print axioms Tracks.tail_isLUB
#print axioms Tracks.no_clearance
#print axioms MixedTracks.contact_phase
#print axioms MixedTracks.contacts
#print axioms MixedTracks.mem_openOrbit
#print axioms MixedTracks.rephase_strict
#print axioms MixedTracks.of_tail_bound
#print axioms MixedTracks.no_clearance
#print axioms five
#print axioms mixed

end SturmianStrictChecks

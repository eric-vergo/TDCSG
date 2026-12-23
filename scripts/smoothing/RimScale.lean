/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing

/-!
# The intermediate scale and holes in the record
-/

open TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim

namespace RimScaleChecks

theorem three_positions :
    IsGreatest {k | ∃ A : Finset ℂ, A.card = k ∧ WordSeparated (1/10000) (3/40000) 7 3 A}
      392 :=
  separated_intermediate (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 2

theorem width_fraction (h : ℝ) (hh : 0 < h) (hs : h ≤ 1/10000)
    (n : ℕ) (hn : n ≠ 0) : strictRate h (3 * h / 4) n = ENNReal.log 7 :=
  strictRate_intermediate hh hs (by linarith) (by linarith) hn

theorem missed_position :
    SampleMaximum (1/10000) (3/40000) 7 {0, 1} 56 ∧
    SampleMaximum (1/10000) (3/40000) 7 {0, 2} 64 ∧
    SampleMaximum (1/10000) (1/80000) 7 {0, 1} 162 ∧
    SampleMaximum (1/10000) (1/80000) 7 {0, 2} 324 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sampled_intermediate (I := {0, 1}) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by simp)
  · exact sampled_intermediate (I := {0, 2}) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by simp)
  · exact sampled_fine (I := {0, 1}) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by simp)
  · exact sampled_fine (I := {0, 2}) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by simp)

theorem far_gap :
    SampleMaximum (1/10000) (3/40000) 4 {3, 4, 10, 11} (64 * 49) :=
  sampled_intermediate (I := {3, 4, 10, 11}) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by simp)

theorem unequal_fibers (c : ℤ → Option Bool) :
    Nat.card ↥(gapWords (1/10000) 1 1 true true c) = 5 ∧
    Nat.card ↥(gapWords (1/10000) 1 1 true false c) = 4 :=
  ⟨card_gapWords (by norm_num) (by norm_num) 1 1 true true c,
    card_gapWords (by norm_num) (by norm_num) 1 1 true false c⟩

/-- A switch and a small stay on the incoming edge can merge even when a fine
measurement separates them. -/
theorem merged_pair (h : ℝ) (hh : 0 < h) (hs : h ≤ 1 / 10000) :
    ∃ x ∈ layer h, ∃ y ∈ layer h, h / 4 ≤ dist x y ∧ dist x y ≤ 3 * h / 4 := by
  have hs' : h ≤ 1 / 100 := by linarith
  have hsig : |(1 : ℝ)| = 1 := by norm_num
  obtain ⟨p, hp, hc⟩ := exists_mark hsig (fun _ ↦ none)
  obtain ⟨q, hq, hd⟩ := exists_mark hsig (fun j ↦ if j = -1 then some true else none)
  obtain ⟨z, ⟨hz, hr⟩, _⟩ := unique_orbit hh hs' p.property
  obtain ⟨w, ⟨hw, ht⟩, _⟩ := unique_orbit hh hs' q.property
  refine ⟨z 0, ⟨z, hz, rfl⟩, w 0, ⟨w, hw, rfl⟩, ?_, ?_⟩
  · by_contra! hlt
    have e := (read_of_dist_lt hh hs' hz hw hr ht 0 hlt).2.1
    simp [hc, hd] at e
  · apply (dist_le_iff_largeStay hh hs (by linarith) (by linarith) hz hw hr ht 0).mpr
    simp [upper, hp, hq, hc, hd, largeStay]

#print axioms dist_le_iff_largeStay
#print axioms sampled_codes
#print axioms card_gapWords
#print axioms sampled_intermediate
#print axioms sampled_fine
#print axioms runs_range_succ
#print axioms separated_intermediate
#print axioms strictRate_intermediate
#print axioms three_positions
#print axioms width_fraction
#print axioms missed_position
#print axioms far_gap
#print axioms unequal_fibers
#print axioms merged_pair

end RimScaleChecks

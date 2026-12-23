/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing

/-!
# Physical sampling of one two-sided logistic layer at two scales
-/

open Dynamics TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim

namespace RimResolutionChecks

theorem three_words :
    Resolution (1/10000) (1/2) 7 3 8 ∧
    Resolution (1/10000) (1/80000) 7 3 1458 :=
  ⟨resolution_coarse (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) 3,
    resolution_fine (m := 3) (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by decide)⟩

theorem entropy_pair :
    let T := word 1 7 (1/10000)
    let K := layer (1/10000)
    netEntropyEntourage T K {p | dist p.1 p.2 < 1/2} = ENNReal.log 2 ∧
    netEntropyEntourage T K {p | dist p.1 p.2 < 1/80000} = coverEntropy T K ∧
    coverEntropy T K = ENNReal.log 9 := by
  have e := entropy_layer (n := 7) (h := 1/10000) (by norm_num) (by norm_num) (by decide)
  exact ⟨entropy_coarse (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num),
    (entropy_fine (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)).trans e.symm,
    e⟩

theorem no_observations : ¬ Resolution (1/10000) (1/80000) 7 0 (2 * 9 ^ 0) := by
  obtain ⟨a, ha, _⟩ := unique_signedCode (h := 1/10000) (by norm_num) (by norm_num)
    (show |(1 : ℝ)| = 1 by norm_num) (fun _ ↦ none)
  intro h
  have he := h.2.1
  rw [netMaxcard_zero _ ⟨a, ha.mem_side.1⟩] at he
  norm_num at he

/-- The initial side and all future marks miss a distinction visible at width scale. -/
theorem missing_incoming {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 100) :
    ∃ p q : Itinerary, ∃ z w : ℤ → ℂ,
      Orbit h z ∧ Orbit h w ∧ Reads h p z ∧ Reads h q w ∧
      upper p 0 = upper q 0 ∧ (∀ j, j ≠ -1 → mark p j = mark q j) ∧
      mark p (-1) ≠ mark q (-1) ∧ h / 4 ≤ dist (z 0) (w 0) ∧
      dist (z 0) (w 0) ≤ 24 * h := by
  have hsig : |(1 : ℝ)| = 1 := by norm_num
  obtain ⟨p, hp, hc⟩ := exists_mark hsig (fun _ ↦ none)
  obtain ⟨q, hq, hd⟩ := exists_mark hsig (fun j ↦ if j = -1 then some true else none)
  obtain ⟨z, ⟨hz, hr⟩, _⟩ := unique_orbit hh hs p.property
  obtain ⟨w, ⟨hw, ht⟩, _⟩ := unique_orbit hh hs q.property
  have hu : upper p 0 = upper q 0 := by simp [upper, hp, hq]
  have hne : mark p (-1) ≠ mark q (-1) := by simp [hc, hd]
  refine ⟨p, q, z, w, hz, hw, hr, ht, hu, ?_, hne, ?_, dist_same_side hh hs hz hw hr ht 0 hu⟩
  · intro j hj
    simp [hc, hd, hj]
  · exact le_of_not_gt fun hlt ↦ hne (by simpa using
      (read_of_dist_lt hh hs hz hw hr ht 0 hlt).2.1)

#print axioms upper_of_dist_lt
#print axioms dist_of_upper_eq
#print axioms dist_same_side
#print axioms dist_reference
#print axioms turn_level
#print axioms read_of_dist_lt
#print axioms dist_same_read
#print axioms fineCode_surjective
#print axioms fineCode_eq_iff
#print axioms resolution_coarse
#print axioms resolution_fine
#print axioms entropy_coarse
#print axioms entropy_fine
#print axioms entropy_crossover
#print axioms three_words
#print axioms entropy_pair
#print axioms no_observations
#print axioms missing_incoming

end RimResolutionChecks

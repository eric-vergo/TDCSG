/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/

import TDCSG.Walls

open Set Metric TDCSG TDCSG.Supercritical TDCSG.Five TDCSG.Five.EdgeTranscript
open TDCSG.Tiling.PatternSynthesis
open TDCSG.Walls TDCSG.Walls.AdaptiveRow TDCSG.Walls.LinearCrop

namespace LinearCropCheck

/-- The same surviving sites read all 392 packets with a uniform physical offset. -/
theorem radius_four (E : Set ℂ) (hE : ¬ RelativelyDense E) :
    ∃ (N : ℝ) (c : ℂ) (u : Fin 196 → ℂ),
      closedBall c N ⊆ Eᶜ ∧ Installed 4 E u ∧ Function.Injective u ∧
      (∃ t : Tree E 9, t.Uses u ∧
        ∀ i : Fin 392, ∀ z ∈ closedBall (seed i) (1 / 188640), ∀ a : ℂ, ‖a‖ ≤ 1 / 188640 →
          t.run (observation 4 E c N (z + a)) = i.val) ∧
      ¬ (∃ t : Tree E 8, t.Uses u ∧
        ∀ i : Fin 392, ∀ z ∈ closedBall (seed i) (1 / 94320),
          t.run (observation 4 E c N z) = i.val) := by
  have hr := necklaceRadius_five_lt_four.le
  obtain ⟨C, hC, h⟩ := LinearCrop.install hr
  obtain ⟨c, hc⟩ := exists_surviving_crop hE (show 0 < C * (196 : ℝ) by positivity)
  obtain ⟨a, -, ha⟩ := h 196 (by decide) E c hc
  have hd (d : ℕ) := ha.depth_iff (d := d) hr (by decide)
  obtain ⟨t, ht, ht'⟩ := (hd (d := 9)).mpr (by decide)
  have he : tolerance 4 196 = 1 / 188640 := by norm_num [tolerance, step]
  have he' : 2 * tolerance 4 196 = 1 / 94320 := by norm_num [he]
  refine ⟨_, c, _, hc, ha.installed hr (by decide), ha.injective hr (by decide), ⟨t, ht, ?_⟩, ?_⟩
  · intro i z hz b hb
    exact ht' i _ (add_mem_packet (by rwa [he]) (by rwa [he]))
  · rw [← he']
    exact mt (hd (d := 8)).mp (by decide)

/-- With no erasure, translating the crop still cannot beat the linear lower bound. -/
theorem radius_four_lower {N : ℝ} {c : ℂ} {u : Fin 196 → ℂ} (hu : Installed 4 ∅ u)
    (h : ∀ j, u j ∈ closedBall c N) : (131 : ℝ) / 2 ≤ N := by
  have hl := crop_radius_ge necklaceRadius_five_lt_four.le (by decide : 6 ≤ 196) hu h
  norm_num at hl
  linarith

/-- Even an unrestricted measurement cannot distinguish overlapping closed packets. -/
theorem radius_four_overlap (read : ℂ → ℕ) :
    ¬ (∀ i : Fin 392, ∀ z ∈ closedBall (seed i) (1 / 786), read z = i.val) := by
  intro h
  have hw := packet_radius_lt (by decide : 0 < 196) h
  norm_num [step] at hw

/-- A prescribed translated crop is enough already at the necklace radius for one site. -/
example :
    ∃ N > (0 : ℝ), ∀ c : ℂ, ∃ u : Fin 1 → ℂ,
      InstalledInCrop (necklaceRadius 5) ∅ c N u ∧
      ∃ t : Tree ∅ 1, t.Uses u ∧
        ∀ i : Fin 2, ∀ z ∈ closedBall (seed i) (2 * tolerance (necklaceRadius 5) 1),
          t.run (observation (necklaceRadius 5) ∅ c N z) = i.val := by
  obtain ⟨C, hC, h⟩ := LinearCrop.install (r := necklaceRadius 5) le_rfl
  refine ⟨C, hC, fun c ↦ ?_⟩
  obtain ⟨a, -, ha⟩ := h 1 (by decide) ∅ c (by simp)
  have ha' : InstalledInCrop (necklaceRadius 5) ∅ c C (Label.internal ∘ a) := by simpa using ha
  exact ⟨_, ha', (ha'.depth_iff le_rfl (by decide)).mpr (by decide)⟩

#print axioms exists_crop_factor
#print axioms LinearCrop.valid_seed
#print axioms LinearCrop.install
#print axioms exists_surviving_crop
#print axioms InstalledInCrop.installed
#print axioms InstalledInCrop.depth_iff
#print axioms LinearCrop.common_table
#print axioms packet_radius_lt
#print axioms crop_radius_ge_of_centers
#print axioms crop_radius_ge
#print axioms radius_four
#print axioms radius_four_lower
#print axioms radius_four_overlap

end LinearCropCheck

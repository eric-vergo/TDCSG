/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.MidpointLensGlobal

open Metric Set TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Five TDCSG.Walls.FiniteCut

#print axioms exists_midpoint_centerWalk
#print axioms exists_word_of_common_centerWalk
#print axioms exists_midpoint_descent_word
#print axioms exists_word_on_midpointLens
#print axioms exists_word_on_criticalTranslationLens
#print axioms cyclotomicWindow_at_critical
#print axioms isLeast_cyclotomicWindow_all
#print axioms word_on_criticalLens_iff

namespace TDCSG.Checks.MidpointLens

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

private theorem zero_threshold : T 0 = R := by
  have hn : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩
  exact ((infinite_orbit_iff_seedThreshold_le hn).mp Supercritical.five_critical_coexistence.1)
    |>.antisymm ((isLeast_seedThreshold hn).2 (mem_range_self 0))

/-- The same nonidentity word is valid at both displayed points of the lens.
At each point one endpoint touches the boundary of the disk. -/
theorem boundary_lens_word (k : ℕ) :
    ∃ w, (∀ z, globalWord 5 w z = z + chordScale k) ∧
      WordValid 5 (R + ‖chordScale k‖) w 0 0 ∧
      WordValid 5 (R + ‖chordScale k‖) w (-chordScale k) (-chordScale k) := by
  have h := cyclotomicWindow_at_critical zero_threshold (B := 1) one_pos k
  obtain ⟨w, hw, hv⟩ := h 1 (one_mem _)
  refine ⟨w, fun z ↦ by simpa only [mul_one] using hw z, ?_, ?_⟩
  · simpa using hv 0 (by simp) (by simp)
  · simpa using hv (-1) (by simp) (by simp)

/-- Equal nominal endpoints recover the exact active-word test on the whole ball. -/
theorem aligned_lens_iff {g : ℂ → ℂ} {x : ℂ} {ρ : ℝ} (hg : ∃ w, globalWord 5 w = g)
    (hx : T x = R) (hy : T (g x) = R) (hρ : 0 < ρ) :
    (∃ w, globalWord 5 w = g ∧ ∀ z, dist z x ≤ ρ → dist (g z) (g x) ≤ ρ →
      WordValid 5 (R + ρ) w z z) ↔ Active 5 R g x := by
  simpa using word_on_criticalLens_iff hg hx hy hρ

/-- The lens has both boundary-touching seeds even beyond the mismatch range of
the initial small-mismatch theorem. -/
theorem large_mismatch_lens :
    let d := 2 * Five.Cyc.embed pointE
    let g := fun z : ℂ ↦ z + d
    1 / 5 ≤ dist (g 0) 0 ∧
      ∃ w, globalWord 5 w = g ∧
        WordValid 5 (R + ‖d‖) w 0 0 ∧ WordValid 5 (R + ‖d‖) w (-d) (-d) := by
  let E := Five.Cyc.embed pointE
  let d := 2 * E
  let g := fun z : ℂ ↦ z + d
  have hE : 1 < ‖E‖ := by
    by_contra! h
    have hn : ‖E + 1‖ ≤ 2 := (norm_add_le E 1).trans (by
      rw [norm_one]
      linarith)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, norm_embed_pointE_add_one_sq,
      Real.one_lt_goldenRatio]
  have hd : 2 < ‖d‖ := by
    rw [show d = 2 * E from rfl, norm_mul, Complex.norm_two]
    linarith
  have hscale : chordScale 0 = d := by simp [chordScale, d, E]
  obtain ⟨w, hw, -⟩ := boundary_lens_word 0
  have hg : ∃ w, globalWord 5 w = g := ⟨w, funext fun z ↦ by rw [hw, hscale]⟩
  have hne : g 0 ≠ 0 := by
    simpa [g] using norm_pos_iff.mp (zero_lt_two.trans hd)
  obtain ⟨v, hv, hf⟩ := (word_on_criticalLens_iff hg zero_threshold zero_threshold
    (zero_lt_two.trans hd)).mpr (.inl hne)
  refine ⟨?_, v, hv, hf 0 (by simp) (by simp [g, dist_zero_right]), ?_⟩
  · simpa only [g, zero_add, dist_zero_right] using (show 1 / 5 ≤ ‖d‖ by linarith)
  · exact hf (-d) (by simp [dist_zero_right]) (by simp [g])

#print axioms boundary_lens_word
#print axioms aligned_lens_iff
#print axioms large_mismatch_lens

end TDCSG.Checks.MidpointLens

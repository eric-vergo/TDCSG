/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.CubicItinerary

/-!
# Selected paths versus other paths on the same segment

Run `lake env lean -DwarningAsError=true scripts/critical-radius/CubicItinerary.lean`.
-/

open Set Submodule TDCSG TDCSG.CriticalRadius TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling
open Sturmian CubicItinerary

namespace CubicItineraryChecks

local notation "S" => (1.623576155884373 : ℝ)

/-- The selected marks resist even unbounded gaps. The very same words
also contain an ordinary two-word track starting at every phase. -/
theorem seven_paths :
    ∃ (v : ℂ) (w : Bool × Bool → Word), 0 < ‖v‖ ∧ ‖v‖ < 10 ^ (-12 : ℤ) ∧
      Placed 7 7 S 0 v alpha w ∧
      range (mark alpha 0 v) ⊆ orbit 7 7 S S 0 ∧
      (∀ i, Active 7 7 S (w (choice alpha i)) (mark alpha 0 v i)) ∧
      (∀ f, StrictMono f → ∀ d e : ℂ, ¬ jumps (mark alpha 0 v) f ⊆ {d, e}) ∧
      ∀ x, MixedTracks 7 7 S (fun b ↦ w (false, b)) (bit alpha x) (site v alpha x) := by
  obtain ⟨v, w, hv, h⟩ := seven_alpha (s := S) (ε := 10 ^ (-12 : ℤ))
    (by norm_num) (by positivity)
  refine ⟨v, w, norm_pos_iff.mpr h.ne, hv, h, h.orbit (by decide), fun i ↦ ?_,
    fun _ hf ↦ h.rank.no_pair hf, fun x ↦ ?_⟩
  · exact h.active _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · simpa using h.single alpha_spec.1 alpha_spec.2.1 x

/-- Recutting at signed-block boundaries does not evade the obstruction. -/
theorem seven_cuts :
    ∃ (v : ℂ) (w : Bool × Bool → Word), Placed 7 7 S 0 v alpha w ∧
      ∀ (f : ℕ → ℕ) (u : ℕ → Word), (range f).Infinite →
        (∀ j, u j <:+ w (choice alpha (f j))) → ∀ d e : ℂ,
          ¬ jumps (fun j ↦ point 7 7 (u j) (mark alpha 0 v (f j))) id ⊆ {d, e} := by
  obtain ⟨v, w, -, -, h, -⟩ := seven_paths
  exact ⟨v, w, h, fun _ _ hf hu d e he ↦
    h.no_recut hf hu d e fun _ hx ↦ subset_span (he hx)⟩

/-- No assumptions on the generating set, even on the denominators. -/
theorem arbitrary_alphabet (T : Set ℂ) {v : ℂ} (hv : v ≠ 0) {f : ℕ → ℕ}
    (hf : StrictMono f) (h : jumps (mark alpha 0 v) f ⊆ span ℚ T) :
    ∀ ε > (0 : ℝ), ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ < ε ∧
      ∀ g : ℕ → ℕ, jumps (mark alpha 0 u) g ⊆ span ℤ T := by
  obtain ⟨ha, -, hk⟩ := alpha_spec
  exact (jumps_iff_line (by decide) (by decide) ha hk 0).mpr
    (line_of_jumps (by decide) (by decide) ha hk hv hf h)

/-- An empty alphabet cannot support a nonzero realization even rationally. -/
theorem empty_alphabet {v : ℂ} (hv : v ≠ 0) {f : ℕ → ℕ} (hf : StrictMono f) :
    ¬ jumps (mark alpha 0 v) f ⊆ span ℚ (∅ : Set ℂ) := by
  intro h
  have he := line_of_jumps (by decide) (by decide) alpha_spec.1 alpha_spec.2.2 hv hf h
  simp [CubicRank.Line] at he

theorem zero_scale (a : ℝ) (p : ℂ) : ¬ Full (mark a p 0) := by
  intro h
  exact Nat.zero_ne_one (h.1 (by simp [mark]))

theorem seven_onset :
    Scale.Small 7 alpha ↔
      ∃ p, (orbit 7 7 (criticalRadius 7) (criticalRadius 7) p).Infinite ∧
        Common 7 (criticalRadius 7) p :=
  small_iff_common (by decide) (by decide) alpha_spec.1 alpha_spec.2.1 alpha_spec.2.2

theorem seven_missed (h : Scale.Infimum 7 alpha)
    (hm : ¬ Scale.Supports 7 alpha (criticalRadius 7)) :
    ∃ p, (orbit 7 7 (criticalRadius 7) (criticalRadius 7) p).Infinite ∧
      Common 7 (criticalRadius 7) p :=
  seven_onset.mp
    (((Scale.infimum_iff (by decide) alpha_spec.1 alpha_spec.2.1).mp h).resolve_left hm)

end CubicItineraryChecks

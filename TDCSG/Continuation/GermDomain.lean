/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Radius
public import TDCSG.Supercritical.Basic

/-!
# Strict realization domains
-/

@[expose] public section

open Metric Set Filter Topology TDCSG.Supercritical

namespace TDCSG.Continuation

/-- All seeds realizing a fixed global map by a word with slack. -/
def strictDomain (n : ℕ) (r : ℝ) (g : ℂ → ℂ) : Set ℂ :=
  {x | ∃ s < r, Active n s g x}

variable {n : ℕ} {r : ℝ} {g : ℂ → ℂ}

theorem isOpen_strictDomain (n : ℕ) (hr : 0 < r) (g : ℂ → ℂ) :
    IsOpen (strictDomain n r g) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨s, hs, w, he, hw⟩
  have hw' : wordCost n w x < r := by
    apply lt_of_le_of_lt _ (max_lt hs hr)
    exact (wordCost_le_iff (le_max_right s 0)).mpr (hw.mono (le_max_left s 0))
  have ho := isOpen_lt (lipschitzWith_wordCost n w).continuous (continuous_const (y := r))
  filter_upwards [ho.mem_nhds hw'] with y hy
  exact ⟨_, hy, w, he, (wordCost_le_iff (wordCost_nonneg n w y)).mp le_rfl⟩

theorem isometry_of_strictDomain (h : (strictDomain n r g).Nonempty) : Isometry g := by
  obtain ⟨_, _, _, w, rfl, _⟩ := h
  rw [← run_disks]
  exact (disks n).isometry_run w

end TDCSG.Continuation

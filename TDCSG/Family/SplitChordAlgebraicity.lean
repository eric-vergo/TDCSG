/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitChord
public import TDCSG.Family.SplitChordLimit

/-!
# Algebraicity from supercritical split chords

Split chords of uniformly positive length with uniformly bounded word covers at
all supercritical radii force the critical radius to be algebraic.
-/

@[expose] public section

namespace TDCSG.Family

/-- Uniformly bounded covers and a positive lower bound on total translation length for
supercritical split chords suffice for algebraicity of the critical radius. -/
theorem isAlgebraic_criticalRadius_of_hasSplitChord_forall_gt {n : ℕ}
    (h : ∃ (M : ℕ) (ε : ℝ), 0 < ε ∧ ∀ r : ℝ, criticalRadius n < r → HasSplitChord n r M ε) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨M, ε, hε, h⟩ := h
  have hn : (infiniteRadii n).Nonempty :=
    ⟨criticalRadius n + 1, (h _ (lt_add_one _)).infinite_GG⟩
  exact (hasSplitChord_criticalRadius_of_forall_gt hn hε h).isAlgebraic_criticalRadius

/-- When the critical radius is transcendental, split chords with a fixed cover bound
and a fixed positive total length are absent throughout some neighborhood of it. -/
theorem exists_not_hasSplitChord_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasSplitChord n r M ε := by
  have hfail : ¬ ∀ r : ℝ, criticalRadius n < r → HasSplitChord n r M ε := by
    intro h
    exact hR (isAlgebraic_criticalRadius_of_hasSplitChord_forall_gt ⟨M, ε, hε, h⟩)
  push Not at hfail
  obtain ⟨s, hs, hnot⟩ := hfail
  exact ⟨s, hs, fun r hrs hc ↦ hnot (hc.mono hrs)⟩

end TDCSG.Family

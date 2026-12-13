/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FaceDescent
public import TDCSG.Family.SplitCubeLimit
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.Family.WordCubeThreshold

/-!
# Split cubes near the critical radius

A uniform bound on the number of words covering each face and a positive lower bound
on the sum of the side lengths suffice for algebraicity. At a transcendental critical
radius, split cubes still exist at all larger radii, but with any fixed word bound their
widths tend uniformly to zero.
-/

@[expose] public section

namespace TDCSG.Family

/-- A split cube gives an infinite disk group. -/
theorem HasSplitCube.infinite_GG {n M : ℕ} {r ε : ℝ} (h : HasSplitCube n r M ε) :
    Infinite (GG n n r r) := by
  obtain ⟨_, _, _, _, _, hc⟩ := h
  exact infinite_GG_of_infinite_orbit hc.infinite_orbit

/-- At any supercritical radius there is a split cube of positive width, even with one
word per face. -/
theorem hasSplitCube_of_criticalRadius_lt {n M : ℕ} (hn : (infiniteRadii n).Nonempty)
    (hM : 0 < M) {r : ℝ} (hr : criticalRadius n < r) :
    ∃ ε > 0, HasSplitCube n r M ε := by
  obtain ⟨ε, hε, hc⟩ := hasWordCube_of_criticalRadius_lt hn hr
  exact ⟨ε, hε, hc.hasSplitCube.mono_card hM⟩

/-- Uniformly bounded covers of split cubes of uniformly positive width at all
supercritical radii force the critical radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_hasSplitCube_forall_gt {n : ℕ}
    (h : ∃ (M : ℕ) (ε : ℝ), 0 < ε ∧ ∀ r : ℝ, criticalRadius n < r → HasSplitCube n r M ε) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨M, ε, hε, h⟩ := h
  have hn : (infiniteRadii n).Nonempty :=
    ⟨criticalRadius n + 1, (h _ (lt_add_one _)).infinite_GG⟩
  exact (hasSplitCube_criticalRadius_of_forall_gt hn hε h).isAlgebraic_criticalRadius

/-- At a transcendental critical radius, a prescribed word bound and a positive width
bound exclude split cubes throughout a neighborhood of the threshold. -/
theorem exists_not_hasSplitCube_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasSplitCube n r M ε := by
  have hfail : ¬ ∀ r : ℝ, criticalRadius n < r → HasSplitCube n r M ε := fun h ↦
    hR (isAlgebraic_criticalRadius_of_hasSplitCube_forall_gt ⟨M, ε, hε, h⟩)
  push Not at hfail
  obtain ⟨s, hs, hnot⟩ := hfail
  exact ⟨s, hs, fun r hrs hc ↦ hnot (hc.mono hrs)⟩

/-- If the critical radius is transcendental, then for each positive word bound
there are split cubes at every supercritical radius, with widths tending to zero. -/
theorem hasSplitCube_width_tends_to_zero_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∀ M : ℕ, 0 < M →
      (∀ r > criticalRadius n, ∃ ε > 0, HasSplitCube n r M ε) ∧
        ∀ ε > 0, ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasSplitCube n r M ε := by
  have hn : (infiniteRadii n).Nonempty := by
    by_contra h
    exact hR (CriticalRadius.isAlgebraic_criticalRadius_of_not_nonempty h)
  exact fun M hM ↦ ⟨fun _ ↦ hasSplitCube_of_criticalRadius_lt hn hM,
    fun _ ↦ exists_not_hasSplitCube_of_not_isAlgebraic_criticalRadius hR M⟩

/-- Every order has an algebraic critical radius or has split cubes whose widths
tend to zero at the threshold for every fixed positive word bound. -/
theorem isAlgebraic_criticalRadius_or_hasSplitCube_width_tends_to_zero (n : ℕ) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      ∀ M : ℕ, 0 < M →
        (∀ r > criticalRadius n, ∃ ε > 0, HasSplitCube n r M ε) ∧
          ∀ ε > 0, ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasSplitCube n r M ε :=
  or_iff_not_imp_left.mpr hasSplitCube_width_tends_to_zero_of_not_isAlgebraic_criticalRadius

end TDCSG.Family

end

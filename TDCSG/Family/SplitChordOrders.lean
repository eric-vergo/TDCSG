/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitChordAlgebraicity
import TDCSG.CriticalRadius.EvenOrderBarriers
import TDCSG.Family.SplitChordEight
import TDCSG.Family.SplitChordExamples
import TDCSG.Family.SplitChordTwelve

/-!
# Split chords at quartic orders

Each quartic order admits split chords of uniformly positive length with at most four
words per translation at every supercritical radius. The general split-chord criterion
then gives algebraicity of the critical radius at these orders.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Family

/-- At a quartic order, split chords with a positive lower bound on total length and
at most four words per translation exist at every supercritical radius. -/
theorem exists_hasSplitChord_forall_gt_of_mem_quartic_orders {n : ℕ}
    (h : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    ∃ ε > 0, ∀ r > criticalRadius n, HasSplitChord n r 4 ε := by
  have hle {k : ℕ} {b : ℝ} (hinf : Infinite (GG k k b b))
      (hfinite : ∀ {s : ℝ}, s < b → Finite (GG k k s s)) : b ≤ criticalRadius k := by
    refine le_csInf ⟨b, hinf⟩ fun r hr ↦ le_of_not_gt fun hlt ↦ ?_
    exact not_finite_iff_infinite.2 hr (hfinite hlt)
  have hcritical : ∃ M ≤ 4, ∃ ε > 0, HasSplitChord n (criticalRadius n) M ε := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, exists_hasSplitChord_five⟩
    · obtain ⟨ε, hε, hc⟩ := hasSplitChord_eight
      exact ⟨3, by decide, ε, hε,
        hc.mono (hle infinite_GG_of_splitChord_eight finite_GG_eight_of_lt)⟩
    · exact ⟨2, by decide, exists_hasSplitChord_ten⟩
    · obtain ⟨ε, hε, hc⟩ := hasSplitChord_twelve
      exact ⟨4, le_rfl, ε, hε,
        hc.mono (hle infinite_GG_of_splitChord_twelve finite_GG_twelve_of_lt)⟩
  obtain ⟨M, hM, ε, hε, hc⟩ := hcritical
  refine ⟨ε, hε, fun r hr ↦ ?_⟩
  exact (hc.mono_card hM).mono hr.le

/-- The split-chord criterion gives algebraicity of the critical radius at each quartic order. -/
theorem isAlgebraic_criticalRadius_of_splitChord_of_mem_quartic_orders {n : ℕ}
    (h : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨ε, hε, hc⟩ := exists_hasSplitChord_forall_gt_of_mem_quartic_orders h
  exact isAlgebraic_criticalRadius_of_hasSplitChord_forall_gt ⟨4, ε, hε, hc⟩

end TDCSG.Family

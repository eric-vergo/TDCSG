/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AttainmentTransfer
public import TDCSG.Continuation.CommonTranslations
public import TDCSG.Continuation.RadiusSwitch

/-!
# Exact supercritical continuation domains

For any represented nonidentity motion the closed condition is just the two endpoint
conditions, above the supercritical threshold and also at the fivefold threshold.
For strict activation, the same argument allows all interior endpoints except for the
eight exceptional seeds at the fivefold threshold.
-/

public section

open scoped ENNReal
open Metric TDCSG.Supercritical

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x : ℂ} {g : ℂ → ℂ}

private theorem above_two (h : Admissible n n)
    (hr : superRadius n n < r ∨ (n = 5 ∧ r = necklaceRadius 5)) : 2 < r := by
  rcases hr with hr | ⟨-, rfl⟩
  · exact (two_le_superRadius h).trans_lt hr
  · exact two_lt_necklaceRadius_five

private theorem strict_core (h : Admissible n n)
    (hr : superRadius n n < r ∨ (n = 5 ∧ r = necklaceRadius 5))
    (w : List Letter) (z : ℂ) (hz : ‖z‖ ≤ 1 / 100) (hw : ‖globalWord n w z‖ ≤ 1 / 100) :
    z ∈ strictDomain n r (globalWord n w) := by
  apply strict_of_small_endpoints h.left_le (by norm_num : (0 : ℝ) < 1 / 100)
    (by linarith [above_two h hr]) _ ⟨w, rfl⟩ hz hw
  rw [show 5 * (1 / 100 : ℝ) = 1 / 20 by norm_num]
  exact coreTranslations h hr

theorem active_of_supercritical_endpoints (h : Admissible n n)
    (hr : superRadius n n < r ∨ (n = 5 ∧ r = necklaceRadius 5))
    (hg : ∃ w, globalWord n w = g) (hx : x ∈ closedUnion r) (hy : g x ∈ closedUnion r) :
    Active n r g x := by
  refine active_of_descent (by linarith [h.left_le]) ?_ hg
    (closed_to_small h hr hx) (closed_to_small h hr hy)
  intro w z hz hw
  obtain ⟨s, hs, ha⟩ := strict_core h hr w z hz hw
  exact ha.mono hs.le

theorem strict_of_supercritical_endpoints (h : Admissible n n)
    (hr : superRadius n n < r ∨ (n = 5 ∧ r = necklaceRadius 5))
    (hg : ∃ w, globalWord n w = g) (hx : x ∈ openUnion r) (hy : g x ∈ openUnion r)
    (hx' : n = 5 → r = necklaceRadius 5 → x ∉ fiveNecklace)
    (hy' : n = 5 → r = necklaceRadius 5 → g x ∉ fiveNecklace) :
    x ∈ strictDomain n r g :=
  strict_of_descent (by linarith [h.left_le]) (strict_core h hr) hg
    (strict_to_small h hr hx hx') (strict_to_small h hr hy hy')

theorem strict_of_superRadius_lt (h : Admissible n n) (hr : superRadius n n < r)
    (hg : ∃ w, globalWord n w = g) (hx : x ∈ openUnion r) (hy : g x ∈ openUnion r) :
    x ∈ strictDomain n r g := by
  refine strict_of_supercritical_endpoints h (.inl hr) hg hx hy ?_ ?_ <;>
    rintro rfl rfl <;> exact (hr.ne superRadius_five_eq_necklaceRadius).elim

theorem active_iff_supercritical_endpoints (h : Admissible n n)
    (hr : superRadius n n < r ∨ (n = 5 ∧ r = necklaceRadius 5))
    (hg : ∃ w, globalWord n w = g) (hne : g ≠ id) :
    Active n r g x ↔ x ∈ closedUnion r ∧ g x ∈ closedUnion r :=
  ⟨fun ha ↦ ha.endpoints hne, fun he ↦ active_of_supercritical_endpoints h hr hg he.1 he.2⟩

theorem strictDomain_eq_of_superRadius_lt (h : Admissible n n) (hr : superRadius n n < r)
    (hg : ∃ w, globalWord n w = g) (hne : g ≠ id) :
    strictDomain n r g = openUnion r ∩ g ⁻¹' openUnion r := by
  ext z
  refine ⟨?_, fun hz ↦ strict_of_superRadius_lt h hr hg hz.1 hz.2⟩
  rintro ⟨s, hs, ha⟩
  have hsub : closedUnion s ⊆ openUnion r :=
    Set.union_subset_union (closedBall_subset_ball hs) (closedBall_subset_ball hs)
  exact ⟨hsub (ha.endpoints hne).1, hsub (ha.endpoints hne).2⟩

private theorem mem_closedUnion_of_forall_gt (hs : ∀ s > r, x ∈ closedUnion s) :
    x ∈ closedUnion r := by
  by_contra hx
  have hl : r < dist x leftCenter := lt_of_not_ge fun h ↦ hx (.inl h)
  have hr : r < dist x rightCenter := lt_of_not_ge fun h ↦ hx (.inr h)
  obtain ⟨s, ha, hb⟩ := exists_between (lt_min hl hr)
  rcases hs s ha with h | h
  · exact (lt_min_iff.mp hb).1.not_ge h
  · exact (lt_min_iff.mp hb).2.not_ge h

/-- All closed infimum comparisons give witnesses in this range, including at equality. -/
theorem active_iff_radius_le_of_supercritical (h : Admissible n n)
    (hr : superRadius n n < r ∨ (n = 5 ∧ r = necklaceRadius 5)) :
    Active n r g x ↔ radius n g x ≤ ENNReal.ofReal r := by
  refine ⟨Active.radius_le, fun he ↦ ?_⟩
  by_cases hg : g = id
  · exact ⟨[], hg.symm, trivial⟩
  have ha := (radius_le_iff (by linarith [above_two h hr] : 0 ≤ r)).mp he
  exact active_of_supercritical_endpoints h hr
    (radius_lt_top_iff.mp (he.trans_lt ENNReal.ofReal_lt_top))
    (mem_closedUnion_of_forall_gt fun s hs ↦ ((ha s hs).endpoints hg).1)
    (mem_closedUnion_of_forall_gt fun s hs ↦ ((ha s hs).endpoints hg).2)

theorem full_of_superRadius_lt (h : Admissible n n) (hr : superRadius n n < r) :
    Full n r := by
  rintro g U hU _ ⟨_, -, _, -, w, rfl, -⟩ x hx
  exact strict_of_superRadius_lt h hr ⟨w, rfl⟩ (hU hx).1 (hU hx).2

theorem fifth_switching_gain_of_four_le (hr : 4 ≤ r) :
    Patch 5 r (Letter.glob 5 .a) 0 (r - 1) ∧
      ∃ d > r - 1, ball 0 d ⊆ strictDomain 5 r (Letter.glob 5 .a) ∧
        ¬ Patch 5 r (Letter.glob 5 .a) 0 d := by
  refine fifth_switching_gain_of_full hr (full_of_superRadius_lt five_admissible ?_)
  rw [superRadius_five]
  have hh : Real.sqrt (4 - Real.sqrt 5) < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [show 0 < Real.sqrt 5 by positivity])
  linarith

end TDCSG.Continuation

end

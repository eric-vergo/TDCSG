/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.HeightLarge
public import TDCSG.Supercritical.SmallHeight
public import TDCSG.Supercritical.AnnulusStrict
import TDCSG.Supercritical.FiveEndpoint
import TDCSG.Supercritical.SevenExact
import TDCSG.Supercritical.TenCoverExact

/-! # The attained universal and density thresholds at equal orders -/

public section

open TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ}

namespace Height

/-- The closed overlap has universal infinitude at radius `1.98` at every
equal order from eight on. -/
theorem overlap_le_of_eight_le (hn : 8 ≤ n) : overlapSuperRadius n n ≤ 1.98 := by
  by_cases h : 13 ≤ n
  · exact overlap_le_of_thirteen_le h
  interval_cases n
  · rw [overlapSuperRadius_eight]
    have h₂ : 1.4 ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  · exact overlap_le_nine
  · rw [overlapSuperRadius_ten]
    have h₅ : 2.2 ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  · exact overlap_le_eleven
  · rw [overlapSuperRadius_twelve]
    have h₃ : 1.7 ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith)

end Height

/-- The overlap threshold lies strictly below the closed-union threshold at
 every equal order from eight on. -/
theorem overlapSuperRadius_lt_two_of_eight_le (hn : 8 ≤ n) : overlapSuperRadius n n < 2 :=
  (Height.overlap_le_of_eight_le hn).trans_lt (by norm_num)

/-- The universal infinitude threshold on the closed union is two at every
equal order from eight on. -/
theorem superRadius_eq_two_of_eight_le (hn : 8 ≤ n) : superRadius n n = 2 := by
  rw [superRadius_eq_max_two_overlapSuperRadius (admissible_of_seven_le (by omega) (by omega)),
    max_eq_left (overlapSuperRadius_lt_two_of_eight_le hn).le]

/-- The two density predicates on the closed union both start at radius two
at every equal order from eight on. -/
theorem density_iff_of_eight_le (hn : 8 ≤ n) (hr : 0 < r) :
    (HasDense n n r (closedUnion r) ↔ 2 ≤ r) ∧ (AllDense n n r (closedUnion r) ↔ 2 ≤ r) :=
  density_iff_of_overlapSuperRadius_lt_two (admissible_of_seven_le (by omega) (by omega))
    (overlapSuperRadius_lt_two_of_eight_le hn) hr

/-- At radius two, the strict orbit of each point in the open union other
than the two centres is dense in the closed union. -/
theorem closure_strictOrbit_two_of_eight_le (hn : 8 ≤ n) {p : ℂ} (hp : p ∈ openUnion 2)
    (hl : p ≠ leftCenter) (hr : p ≠ rightCenter) : closure (strictOrbit n 2 p) = closedUnion 2 :=
  closure_strictOrbit_two_of_overlapSuperRadius_lt (admissible_of_seven_le (by omega) (by omega))
    (overlapSuperRadius_lt_two_of_eight_le hn) hp hl hr

/-- The admissible equal orders consist of five, seven, and the orders from eight on. -/
theorem Admissible.eq_five_or_eq_seven_or_eight_le (h : Admissible n n) :
    n = 5 ∨ n = 7 ∨ 8 ≤ n := by
  have hl := h.lcm
  rw [Nat.lcm_self] at hl
  omega

/-- The closed-union universal infinitude threshold at every admissible equal order. -/
theorem superRadius_eq_of_admissible_equal {n : ℕ} (h : Admissible n n) :
    superRadius n n = if n = 5 then 2 * √(4 - √5) else if n = 7 then necklaceRadius 7 else 2 := by
  rcases h.eq_five_or_eq_seven_or_eight_le with rfl | rfl | hn
  · simpa using superRadius_five
  · simpa using superRadius_seven
  · simpa [show n ≠ 5 by omega, show n ≠ 7 by omega] using superRadius_eq_two_of_eight_le hn

/-- For the closed action at any admissible equal order, both density predicates
start at the universal infinitude threshold on each of the three seed domains. -/
theorem density_iff_of_admissible_equal {n : ℕ} {r : ℝ} (h : Admissible n n)
    (hr : 0 < r) (D : Set ℂ)
    (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    (HasDense n n r D ↔ superRadius n n ≤ r) ∧ (AllDense n n r D ↔ superRadius n n ≤ r) := by
  rcases h.eq_five_or_eq_seven_or_eight_le with rfl | rfl | hn
  · rw [superRadius_five]
    exact (five_properties_iff hr D hD).2.2
  · rw [superRadius_seven]
    exact (seven_properties_iff hr D hD).2.2
  · rw [superRadius_eq_two_of_eight_le hn]
    obtain ⟨he, ha⟩ := density_iff_of_eight_le hn hr
    rcases hD with rfl | rfl | rfl
    · exact ⟨he, ha⟩
    · exact ⟨(hasDense_openUnion_iff_closedUnion hr).trans he,
        (allDense_openUnion_iff_closedUnion hr).trans ha⟩
    · exact ⟨(hasDense_overlap_iff_closedUnion hr).trans he,
        (allDense_overlap_iff_closedUnion hr).trans ha⟩

end TDCSG.Supercritical

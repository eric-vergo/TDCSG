/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Walls

open Set Metric TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Five TDCSG.Five.EdgeTranscript TDCSG.Walls.StarModel TDCSG.Walls.AdaptiveRow

namespace AdaptiveRowCheck

variable {E : Set ℂ}

/-- One common radius and chart. Both lower bounds hold even with no erasure. -/
theorem nine_and_196 (hE : ¬ RelativelyDense E) :
    let δ := width 4 392
    δ = 1 / 24711840 ∧
    (∀ i : Fin 392, ∀ z ∈ closedBall (seed i) δ, (orbit 5 5 4 4 z).Infinite) ∧
    Adaptive 4 392 δ E 9 ∧ Fixed 4 392 δ E 196 ∧
    ¬ Adaptive 4 392 δ ∅ 8 ∧ ¬ Fixed 4 392 δ ∅ 195 ∧ ¬ Fixed 4 392 δ ∅ 10 := by
  obtain ⟨-, ho, h⟩ := exact_costs necklaceRadius_five_lt_four.le (show 2 ≤ 392 by decide)
  obtain ⟨ha, hf⟩ := h E hE
  obtain ⟨ha', hf'⟩ := h ∅
    (Walls.OrbitRow.not_relativelyDense_of_bounded Bornology.isBounded_empty)
  exact ⟨by norm_num [width, step], ho, (ha 9).mpr (by decide), (hf 196).mpr (by decide),
    mt (ha' 8).mp (by decide), mt (hf' 195).mp (by decide), mt (hf' 10).mp (by decide)⟩

/-- Nine reads per path suffice with 196 installed addresses across all branches.
Even arbitrary depth cannot shrink the menu to 195 addresses. -/
theorem common_list (hE : ¬ RelativelyDense E) :
    Budget 4 392 (width 4 392) E 196 9 ∧
      ∀ d, ¬ Budget 4 392 (width 4 392) E 195 d := by
  constructor
  · exact (budget_iff necklaceRadius_five_lt_four.le (by decide) hE).mpr (by decide)
  intro d ht
  have := ht.fixed.card_le necklaceRadius_five_lt_four.le (by decide)
    (width_pos necklaceRadius_five_lt_four.le _).le
  omega

/-- The erasure must be known before selecting a finite menu. -/
example {m : ℕ} (u : Fin m → ℂ) :
    ∃ E : Set ℂ, ¬ RelativelyDense E ∧ ∀ j, u j ∈ E :=
  ⟨range u, Walls.OrbitRow.not_relativelyDense_of_bounded (finite_range u).isBounded,
    mem_range_self⟩

/-- At the necklace radius itself the same gap grows exponentially in the depth. -/
theorem powers (hE : ¬ RelativelyDense E) (d : ℕ) :
    let r := necklaceRadius 5
    let n := 2 ^ (d + 1)
    let δ := width r n
    Adaptive r n δ E (d + 1) ∧ ¬ Adaptive r n δ E d ∧
    Fixed r n δ E (2 ^ d) ∧ ¬ Fixed r n δ E (2 ^ d - 1) := by
  have hp : 0 < 2 ^ d := by positivity
  have hn : 2 ≤ 2 ^ (d + 1) := by rw [pow_succ]; omega
  obtain ⟨ha, hf⟩ := (exact_costs (r := necklaceRadius 5) le_rfl hn).2.2 E hE
  dsimp only
  rw [ha, ha, hf, hf, pow_succ]
  omega

/-- Fixed probes cannot solve the three-packet instance with one test. -/
example (hE : ¬ RelativelyDense E) :
    Fixed 4 3 (width 4 3) E 2 ∧ ¬ Fixed 4 3 (width 4 3) E 1 := by
  rw [fixed_iff necklaceRadius_five_lt_four.le (by decide) hE,
    fixed_iff necklaceRadius_five_lt_four.le (by decide) hE]
  decide

/-- The nontriviality assumption on the fixed lower bound matters. -/
example : Fixed 4 1 (width 4 1) E 0 :=
  ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun _ ↦ 0, fun i _ _ ↦ by change 0 = i.val; omega⟩

/-- A completely erased plane cannot supply even the root. -/
example : ¬ Adaptive 4 392 (width 4 392) univ 9 := by
  rintro ⟨t, -⟩
  cases t with
  | node u h _ _ => exact h (mem_univ u)

#print axioms valid_seed
#print axioms interval_test
#print axioms Adaptive.card_le
#print axioms card_le_of_separated
#print axioms Fixed.card_le
#print axioms adaptive_iff
#print axioms fixed_iff
#print axioms Budget.fixed
#print axioms budget_iff
#print axioms exact_costs
#print axioms common_list
#print axioms nine_and_196
#print axioms powers

end AdaptiveRowCheck

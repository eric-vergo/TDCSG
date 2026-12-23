/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.DoublingMinorSeven
import Mathlib.Tactic.NormNum

/-! A sharp support for the forest inequality at seven. -/

open TDCSG.Physics.DoublingMinor

-- Within each layer the three steps occur in cyclic order.
private def col : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 1, 2, 0]
private def row : Fin 9 → Fin 4 := ![0, 1, 2, 3, 3, 3, 0, 1, 2]
private def diff : Fin 9 → Fin 4 := ![3, 3, 3, 0, 1, 2, 0, 1, 2]
private def weights : Fin 9 → ℤ := ![1, 4, 2, 1, 4, 2, -1, -4, -2]

private theorem witness : Obstruction col row diff 7 weights := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨z, hz, hc, hr, hd⟩
  have h₀ := hz 0
  have e₁ := congrFun hc 0
  have e₂ := congrFun hc 1
  have e₃ := congrFun hc 2
  have e₄ := congrFun hr 0
  have e₅ := congrFun hr 1
  have e₆ := congrFun hr 2
  have e₇ := congrFun hd 0
  have e₈ := congrFun hd 1
  have e₉ := congrFun hd 2
  norm_num [block, Fin.sum_univ_succ, row, col, diff, weights] at h₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  omega

example : 16 + Fintype.card (Fin 3) + Fintype.card (Fin 4) + Fintype.card (Fin 4) ≤
    3 * Fintype.card (Fin 9) :=
  sixteen col row diff witness (by decide) (by unfold Function.Surjective; decide)
    (by unfold Function.Surjective; decide) (by unfold Function.Surjective; decide)
    (by decide) (by decide)

#print axioms incidence_bound
#print axioms mixed_bound
#print axioms minor_bound
#print axioms four_rows
#print axioms divisor_bound
#print axioms two_missing
#print axioms bad_minor
#print axioms rank_witness
#print axioms cost_pow
#print axioms seven_cost
#print axioms sixteen
#print axioms witness

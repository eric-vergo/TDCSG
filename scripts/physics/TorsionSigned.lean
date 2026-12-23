/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.TorsionSigned

/-! Signed tests at the first two possible degrees. -/

open Fintype TDCSG.Physics TDCSG.Physics.TorsionSigned TDCSG.Physics.Tetrahedron.Colour

private def weights (a b c : ℚ) : Tetrahedron.Colour → ℚ
  | row => a
  | column => b
  | difference => c

local notation "G" => TorsionGraph.wiring

-- The order of subtraction matters. A mixed-sign triple can reverse the gap.
example : gap G (Fin 2) (weights 1 2 (-1)) = -(64 / 3) * gap G Unit 1 := by
  rw [gap_unit, factor G Unit _ (TorsionGraph.sharp Unit).1]
  norm_num [triple, total, weights]
  ring

-- This triple cancels on every sixteen-edge wiring, even with repeated edges.
example {V : Type} [Fintype V] [DecidableEq V] (d : Fin 16 → V × V) :
    TorsionGraph.read d (TorsionGraph.blend (weights 1 1 (-2))
      (Tetrahedron.projection (ZMod 7 × ZMod 7) Unit)) =
    TorsionGraph.read d (TorsionGraph.blend (weights 1 1 (-2))
      (Tetrahedron.projection (ZMod 49) Unit)) := by
  by_contra h
  have := seventeen d Unit (weights 1 1 (-2)) (by norm_num [total, weights]) (sub_ne_zero.mpr h)
  exact (by decide : ¬17 ≤ card (Fin 16)) this

-- The sum over the possible duplicated entries is a nonzero multiple.
example : ∑ j, gap (double G j) (Fin 3) (weights 1 1 (-2)) = -3136 * gap G Unit 1 := by
  rw [sum_double G _ _ (TorsionGraph.sharp Unit).1 (by norm_num [total, weights]), gap_unit]
  norm_num [triple, energy, weights]
  ring

-- A single index works for two different triples and different replications.
example : ∃ j, gap (double G j) Unit (weights 1 1 (-2)) ≠ 0 ∧
    gap (double G j) (Fin 3) (weights 2 (-5) 3) ≠ 0 := by
  obtain ⟨j, hj⟩ := sharp_seventeen.{0}.2
  exact ⟨j, hj Unit _ (by norm_num [triple, weights]) (by norm_num [total, weights]),
    hj (Fin 3) _ (by norm_num [triple, weights]) (by norm_num [total, weights])⟩

-- One coefficient vanishes. Even a seventeenth entry cannot help.
example (j) : gap (double G j) Unit (weights 1 (-1) 0) = 0 :=
  missing_gap _ _ _ (by norm_num [triple, weights])

-- The diagonal correction also ties for a loop.
example : diagonal (ZMod 7 × ZMod 7) (Fin 3) (weights 2 4 (-7))
    (fun _ : Fin 16 => (false, false)) 0 =
    diagonal (ZMod 49) (Fin 3) (weights 2 4 (-7)) (fun _ : Fin 16 => (false, false)) 0 :=
  diagonal_eq _ _ _ _ (by decide)

#print axioms coeff_turn
#print axioms five
#print axioms shape
#print axioms factor
#print axioms marked_factor
#print axioms sum_excess
#print axioms entry_square
#print axioms diagonal_eq
#print axioms double_gap
#print axioms gap_unit
#print axioms sixteen_iff
#print axioms wiring_iff
#print axioms seventeen
#print axioms fixed_factor
#print axioms sum_double
#print axioms fixed_duplicate
#print axioms sharp_seventeen
#print axioms missing_gap

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.DoublingChain
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! Boundary cases, noncommutative control and two tables of equal order. -/

open Fintype TDCSG.Physics TDCSG.Physics.DoublingTensor DihedralGroup

-- One step forces zero displacement. Its row and closing column share endpoints.
example : contraction (doubling 0) (Tetrahedron.projection (ZMod 7) Unit) = 1 := by
  have h : card {d : ZMod 7 // 1 • d = 0} = 1 := by decide
  rw [doubling_eq, show 2 ^ (0 + 1) - 1 = 1 by rfl, h, Nat.cast_one]

example : (edge (doubling 0) (.inr (0, 0))).2 =
    (edge (doubling 0) (.inr (2, 0))).2 := rfl

-- Without a replica there are no compatible assignments, even for the trivial group.
example : contraction (doubling 0) (Tetrahedron.projection (ZMod 1) (Fin 0)) = 0 := by
  simp [contraction, Tetrahedron.State]

example : (r 1 : DihedralGroup 3) * sr 0 ≠ sr 0 * r 1 := by decide

example : contraction (doubling 1)
    (Tetrahedron.projection (Additive (DihedralGroup 3)) (Fin 2)) = 3 := by
  have h : card {d : Additive (DihedralGroup 3) // 3 • d = 0} = 3 := by decide
  rw [doubling_eq, show 2 ^ (1 + 1) - 1 = 3 by rfl, h]
  norm_num

example : contraction (doubling 2) (Tetrahedron.projection (ZMod 49) (Fin 2)) = 7 ∧
    contraction (doubling 2) (Tetrahedron.projection (ZMod 7 × ZMod 7) (Fin 2)) = 49 := by
  rw [seven_eq, seven_eq]
  exact TorsionCost.seven_separation _

example : card (Vertex 3) = 12 ∧ card (Edge 3) = 22 := sizes 3
example : card (Vertex 4) = 15 ∧ card (Edge 4) = 28 := sizes 4

example : contraction (doubling 4) (Tetrahedron.projection (ZMod 31) Unit) = 31 := by
  have h : card {d : ZMod 31 // 31 • d = 0} = 31 := by decide
  rw [doubling_eq, show 2 ^ (4 + 1) - 1 = 31 by rfl, h]
  norm_num

example : contraction eleven (Tetrahedron.projection (ZMod 121) (Fin 3)) = 11 ∧
    contraction eleven (Tetrahedron.projection (ZMod 11 × ZMod 11) (Fin 3)) = 121 :=
  eleven_separation _

#print axioms loopless
#print axioms sizes
#print axioms solutions
#print axioms solutions_displacement
#print axioms contraction_eq
#print axioms doubling_eq
#print axioms seven_eq
#print axioms fifteen_separation
#print axioms logarithmic
#print axioms Chain.bound
#print axioms doubling_minimal
#print axioms eleven_separation

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.TorsionGraphPair

/-! Sharpness, averaging, lifting and paths through unsupported vertices. -/

open Fintype TDCSG.Physics TDCSG.Physics.Tetrahedron.Colour
open TDCSG.Physics.TorsionGraph

-- The coloured witness attains sixteen entries with two microscopic replicas.
example : card (DoublingTensor.Edge 2) = 16 ∧
    TorsionGraph.contraction (DoublingTensor.edge (DoublingTensor.doubling 2))
      (Tetrahedron.projection (ZMod 49) (Fin 2)) = 7 ∧
    TorsionGraph.contraction (DoublingTensor.edge (DoublingTensor.doubling 2))
      (Tetrahedron.projection (ZMod 7 × ZMod 7) (Fin 2)) = 49 := sharp _

-- The matrix here really averages entries before the product.
example {X : Type*} (P : Tetrahedron.Colour → Matrix X X ℚ) (x y : X) :
    blend (fun _ => 1 / 3) P x y =
      (P row x y + P column x y + P difference x y) / 3 := by
  have h : (Finset.univ : Finset Tetrahedron.Colour) = {row, column, difference} := rfl
  simp [blend, h]
  ring

example : read wiring (blend (fun _ => 1 / 3) (Tetrahedron.projection (ZMod 49) Unit)) ≠
    read wiring (blend (fun _ => 1 / 3) (Tetrahedron.projection (ZMod 7 × ZMod 7) Unit)) :=
  (blend_sharp _ _ (fun _ => by norm_num)).2

-- Remove the difference label on the very same wiring.
example (w : Tetrahedron.Colour → ℚ) (h : w difference = 0) :
    read wiring (blend w (Tetrahedron.projection (ZMod 49) Unit)) =
    read wiring (blend w (Tetrahedron.projection (ZMod 7 × ZMod 7) Unit)) :=
  missing w _ _ _ _ (by simp [ZMod.card]) ⟨difference, h⟩

-- Two row edges via vertex 1, one repeated edge and a column loop.
private def path : Fin 4 → Tetrahedron.Colour × Fin 4 × Fin 4
  | 0 => (row, 0, 1)
  | 1 => (row, 1, 2)
  | 2 => (row, 0, 1)
  | 3 => (column, 1, 1)

example : restrict {0, 2} (part path row) ⟨0, by decide⟩ =
    restrict {0, 2} (part path row) ⟨2, by decide⟩ := by
  apply Subtype.ext
  have h₁ : part path row 0 = part path row 1 := same path 0
  have h₂ : part path row 1 = part path row 2 := same path 1
  exact h₁.trans h₂

open Classical in
example : Function.Surjective
    (reduction (part path row) (part path column) (part path difference) 7) := by
  apply (contraction_iff path Unit 7).mp
  by_contra h
  exact (by decide : ¬16 ≤ card (Fin 4)) (sixteen path Unit h)

-- A nonzero relation lifts simultaneously across three two-element blocks.
private def oneBlock (_ : Fin 2) : Unit := ()
private def signs (i : Fin 2) : ℤ := if i = 0 then 1 else -1

example : (∀ i, ¬7 ∣ signs i) ∧
    ¬DoublingMinor.Obstruction oneBlock oneBlock oneBlock 7 signs := by
  have h : DoublingMinor.block oneBlock signs = 0 := by
    funext j
    cases j
    simp [DoublingMinor.block, Fin.sum_univ_two, oneBlock, signs]
  exact ⟨by decide, fun ho => ho.noLift ⟨signs, by simp, h, h, h⟩⟩

-- The prime-eleven bound excludes costs below eighteen.
example {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (g : E → Tetrahedron.Colour × V × V)
    (h : TorsionGraph.contraction g (Tetrahedron.projection (ZMod 121) Unit) ≠
      TorsionGraph.contraction g (Tetrahedron.projection (ZMod 11 × ZMod 11) Unit)) :
    18 ≤ card E := by
  obtain ⟨r, hr, he, _⟩ := cost g Unit (p := 11) (by decide) h
  have hs : ∀ i : Fin 6, Nat.choose i.val (i.val / 2) < 11 := by decide
  by_contra! h'
  exact (hs ⟨r, by omega⟩).not_ge hr

#print axioms count_iff
#print axioms dual_count
#print axioms contraction_iff
#print axioms contraction_le
#print axioms support
#print axioms forest
#print axioms transfer
#print axioms cost
#print axioms cost_pow
#print axioms sixteen
#print axioms sharp
#print axioms read_blend
#print axioms blend_gap_iff
#print axioms blend_sixteen
#print axioms blend_sharp
#print axioms pair_equiv
#print axioms missing
#print axioms wiring_iff

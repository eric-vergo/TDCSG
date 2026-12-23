/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.AnonymousGraph

/-! Anonymous states, with degree, vertex and transcript controls. -/

open Fintype TDCSG.Physics TDCSG.Physics.AnonymousGraph TDCSG.Physics.TorsionSigned
open TDCSG.Physics.Tetrahedron (State Colour projection)
open TDCSG.Physics.Tetrahedron.Colour TDCSG.Physics.TorsionGraph

private def weights (a b c : ℚ) : Colour → ℚ
  | row => a
  | column => b
  | difference => c

-- Two vertices, one microscopic state. The sole assignment collides,
-- so an unrestricted graph and its injective reading can really differ.
example :
    ordinary (fun _ : Unit => (false, true)) (fun _ => (1 : Matrix Unit Unit ℚ)) = 1 ∧
    distinct (fun _ : Unit => (false, true)) (fun _ => (1 : Matrix Unit Unit ℚ)) = 0 := by
  have : IsEmpty (Bool ↪ Unit) := ⟨fun q =>
    Bool.false_ne_true (q.injective (Subsingleton.elim _ _))⟩
  simp [ordinary, distinct]

-- Both the loop and the parallel entries survive identification.
example (e : Fin 3) :
    identify (fun i : Fin 3 => if i = 0 then (true, true) else (false, true)) ⊤ e =
      (Quotient.mk ⊤ true, Quotient.mk ⊤ true) := by
  exact Prod.ext (Quotient.sound trivial) (Quotient.sound trivial)

variable (H : Type) [Fintype H] [Nonempty H]
  (e : State (ZMod 49) H ≃ State (ZMod 7 × ZMod 7) H)

-- Uniform averaging still separates at sixteen.
example :
    Separates 16 ((blend (fun _ => 1/3) (projection (ZMod 7 × ZMod 7) H)).submatrix e e)
      (blend (fun _ => 1/3) (projection (ZMod 49) H)) := by
  rw [polynomial_iff]
  norm_num [Available, triple, total]

-- Cancellation and recovery with all three colours.
example (n : ℕ) :
    Separates n ((blend (weights 1 1 (-2)) (projection (ZMod 7 × ZMod 7) H)).submatrix e e)
      (blend (weights 1 1 (-2)) (projection (ZMod 49) H)) ↔ 17 ≤ n := by
  rw [polynomial_iff]
  norm_num [Available, triple, total, weights]
  omega

-- A missing colour prevents separation at every degree.
example (n : ℕ) :
    ¬ Separates n ((blend (weights 1 (-1) 0) (projection (ZMod 7 × ZMod 7) H)).submatrix e e)
      (blend (weights 1 (-1) 0) (projection (ZMod 49) H)) := by
  rw [polynomial_iff]
  norm_num [Available, triple, weights]

-- Discarding collisions preserves a signed gap on the same nine vertices.
example :
    distinct wiring (fun _ => blend (weights 1 2 (-1)) (projection (ZMod 7 × ZMod 7) (Fin 3))) ≠
    distinct wiring (fun _ => blend (weights 1 2 (-1)) (projection (ZMod 49) (Fin 3))) := by
  have h := (TorsionSigned.wiring_iff (Fin 3) (weights 1 2 (-1))).mpr
    (by norm_num [weights, total, triple])
  rw [gap_distinct wiring _ _ (DoublingTensor.sizes 2).1] at h
  exact sub_ne_zero.mp (right_ne_zero_of_mul h)

-- Eight vertices still fail with an arbitrary number of entries.
example {E : Type} [Fintype E] (d : E → Fin 8 × Fin 8) (w : Colour → ℚ) :
    distinct d (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) =
    distinct d (fun _ => blend w (projection (ZMod 49) H)) := by
  by_contra h
  exact (by decide : ¬ 9 ≤ card (Fin 8)) (distinct_bound d H w le_rfl h).1

-- An arbitrary adaptive branch with fifteen exact coloured queries.
example [DecidableEq H] (q : Policy (Fin 15) (State (ZMod 49) H)) (a : Fin 15 → ℚ) :
    transcript (projection (ZMod 49) H) q a =
      transcript (fun k => (projection (ZMod 7 × ZMod 7) H k).submatrix e e) q a :=
  transcript_eq H (Equiv.refl _) e q a (by decide)

#print axioms partition
#print axioms ordinary_iff
#print axioms gap_eq_distinct
#print axioms coeff_distinct
#print axioms gap_distinct
#print axioms orbit_sum
#print axioms separates_iff
#print axioms distinct_iff
#print axioms polynomial_iff
#print axioms transcript_eq
#print axioms probability_gap

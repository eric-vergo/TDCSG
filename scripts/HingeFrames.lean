/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.HingeFrames

open Complex Equiv Metric TDCSG TDCSG.Family TDCSG.Physics.HingeSpin
open TDCSG.Physics.SpinMask (center eval eval_append eval_single gate gate_fst Word)

private def mixed : Word := [(false, -1), (true, 1)]

example : ∃! S : Finset (Fin 6),
    register43.relativeSign (mixed ++ parkedWord43) mixed S ∧
      (Odd 4 ∨ Odd 3 ∨ Even S.card) := by
  apply register43.relativeSign_existsUnique
  intro i
  rw [eval_append, Prod.fst_mul, Perm.mul_apply, parked_singleton43.1, Perm.one_apply]

example : Nat.card (register43.RegisteredLifts (register43.turn false)) = 64 := by
  rw [register43.card_registeredLifts (register43.turn_mem_positionGroup false)]
  decide

example (P : Register (Fin 3) 2 2 2) :
    Nat.card (P.RegisteredLifts (P.turn true)) = 4 := by
  rw [P.card_registeredLifts (P.turn_mem_positionGroup true)]
  decide

private theorem dist_center (b : Bool) : dist leftCenter (center b) < 3 := by
  cases b
  · simp [center]
  · rw [show center true = rightCenter from rfl, dist_eq_norm, leftCenter, rightCenter,
      show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num]
    norm_num

private noncomputable def centered : Register (Fin 1) 1 1 3 where
  site := fun _ ↦ leftCenter
  injective := fun {_ _} _ ↦ Subsingleton.elim _ _
  radius_pos := by norm_num
  joint := 0
  turn := fun _ ↦ 1
  step b _ := by
    rw [gate_fst (by norm_num : (0 : ℝ) ≤ 3), diskPerm_apply,
      show (if b then 1 else 1 : ℕ) = 1 by simp]
    have h := iterate_diskRotation_self (n := 1) (by decide) (c := center b) (r := 3)
    simpa using congrFun h leftCenter
  clear b _ := (dist_center b).ne
  cover _ := Or.inl (dist_center false)
  overlap i := ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨dist_center false, dist_center true⟩⟩
  reachable _ i _ := ⟨0, Subsingleton.elim _ _⟩
  card_active b := by
    rw [show order 1 1 b = 1 by cases b <;> rfl, Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, dist_center b⟩, fun _ ↦ Subsingleton.elim _ _⟩

example : centered.squaredFrame 0 = 1 := by
  have h : centered.active false 0 := dist_center false
  rw [Register.squaredFrame, ite_eq_left h, Register.cycleField]
  simp [centered, center]

example : ∃! S : Finset (Fin 1), centered.relativeSign [(false, 1)] [] S ∧
    (Odd 1 ∨ Odd 1 ∨ Even S.card) := by
  apply centered.relativeSign_existsUnique
  intro i
  simpa [centered] using centered.step false i

example (i : Fin 6) :
    (eval 4 4 2 DoubleJoint.round).1 (DoubleJoint.site i) = DoubleJoint.site i ∧
    spinLiftPhase (eval 4 4 2 DoubleJoint.round) (DoubleJoint.site i) ^ 2 = -1 :=
  ⟨DoubleJoint.round_fixes i, DoubleJoint.round_phase_sq i⟩

example (i : Fin 6) (negate : Bool) :
    (eval 4 4 2 DoubleJoint.round).2 (DoubleJoint.site i, ![1, 0]) ≠
      (DoubleJoint.site i, if negate then -(![1, 0] : SpinFiber) else ![1, 0]) :=
  DoubleJoint.round_ne_signed i negate

#print axioms Register.squaredFrame_turn
#print axioms exists_signs_of_field
#print axioms Register.relativeSign_existsUnique
#print axioms Register.liftEquivOfMem
#print axioms Register.card_registeredLifts
#print axioms two_center_ratios_ne
#print axioms DoubleJoint.single_paths
#print axioms DoubleJoint.round_phase
#print axioms DoubleJoint.round_ne_signed

def main : IO Unit :=
  IO.println "Checked hinge lift counts, the order-one centre, and the six-site double joint."

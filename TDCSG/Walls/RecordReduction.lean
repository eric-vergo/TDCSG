/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.RecordRay

/-!
# Local reductions of literal presentations

Deleting adjacent inverse turns or a full power preserves the physical action.
A full power has one test centre before deletion. At order five the positive
straight-ray block represents the shorter opposite-turn block.
-/

@[expose] public section

open TDCSG.Family

namespace TDCSG.Exterior

theorem run_cancel_pair (n : ℕ) (r : ℝ) (p q : List Letter) (l : Letter) :
    run n r (p ++ [l, inverseLetter l] ++ q) = run n r (p ++ q) := by
  funext x
  rw [run_append, run_append, run_append]
  change run n r q (step n r (inverseLetter l) (step n r l (run n r p x))) = _
  rw [step_inverse]

/-- Every turn of a one-centre run selects the same side of the test disk. -/
theorem run_replicate (n : ℕ) (r : ℝ) (k : ℕ) (l : Letter) (x : ℂ) :
    run n r (List.replicate k l) x =
      if r < dist x l.center then l.center + l.factor n ^ k * (x - l.center) else x := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ, run, step]
    by_cases h : r < dist x l.center
    · rw [ite_eq_left h, ih, l.dist_glob, ite_eq_left h, ite_eq_left h, Letter.glob, pow_succ]
      ring
    · rw [ite_eq_right h, ih, ite_eq_right h, ite_eq_right h]

theorem factor_full_power {n : ℕ} (hn : 0 < n) (l : Letter) : l.factor n ^ n = 1 := by
  cases l <;>
    first
    | exact exp_rotationAngle_pow_self hn.ne'
    | exact zeta_pow hn

theorem run_cancel_power {n : ℕ} (hn : 0 < n) (r : ℝ) (p q : List Letter) (l : Letter) :
    run n r (p ++ List.replicate n l ++ q) = run n r (p ++ q) := by
  funext x
  rw [run_append, run_append, run_append, run_replicate, factor_full_power hn]
  simp

theorem run_five_rayBlock (r : ℝ) : run 5 r (rayBlock 5) = run 5 r [.a, .bInv] := by
  funext x
  rw [rayBlock, run, run, run, run, run_replicate]
  have h : Letter.factor 5 .b ^ 4 = Letter.factor 5 .bInv := by
    apply mul_right_cancel₀ (show Letter.factor 5 .b ≠ 0 from Complex.exp_ne_zero _)
    rw [← pow_succ, factor_full_power (n := 5) (by decide) .b]
    simp [Letter.factor, ← Complex.exp_add]
  rw [h]
  rfl

end TDCSG.Exterior

end

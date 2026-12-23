/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Checks for the eight-letter logistic return and its separation cost

Run `lake env lean scripts/smoothing/SwitchGrowth.lean`.
-/

open scoped Real
open TDCSG.Smoothing TDCSG.Smoothing.SwitchGrowth

namespace SwitchGrowthChecks

example : word 1 = [false, false, false, false, true, true, true, true] := rfl

example : (twist 0 left.turn)^[4] p = p ∧ (twist 1 right.turn)^[4] p = p :=
  ⟨left_return, right_return⟩

example : xCoord (derivative p) = 2 ∧ yCoord (derivative p) = 1 := by
  have h := derivative_coords p
  norm_num [xCoord, yCoord, p] at h ⊢
  exact h

example : xCoord (derivative (p - 1)) = 1 ∧ yCoord (derivative (p - 1)) = 1 := by
  have h := derivative_coords (p - 1)
  norm_num [xCoord, yCoord, p, Complex.sub_re, Complex.sub_im] at h ⊢
  exact h

example : xCoord ((leftShear.comp rightShear) p) = 1 := by
  norm_num [leftShear, rightShear, xCoord, yCoord, p, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]

/-- At equal cost, the mixed word beats every pure run for arbitrarily close
positive radial perturbations. -/
theorem same_budget {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), 0 < dist (seed ε) p ∧ dist (seed ε) p < η ∧
      ∀ d : Bool,
        dist (forwardWord left.turn right.turn (List.replicate 160 d) (seed ε))
          (forwardWord left.turn right.turn (List.replicate 160 d) p) <
        dist (forwardWord left.turn right.turn (word 20) (seed ε))
          (forwardWord left.turn right.turn (word 20) p) := by
  obtain ⟨ε, hε, hd, hη', he⟩ := exists_expansion 20 hη
  have h₁ : 1 + (160 : ℝ) * (π / 2 + 1 / 4) < 361 := by linarith [Real.pi_lt_four]
  have h₂ : (361 : ℝ) < (3 / 2) ^ 20 / 2 := by norm_num
  refine ⟨ε, hε, hd, hη', fun d ↦ ?_⟩
  rw [forwardWord_word_fix]
  exact (pure_bound d 160 (seed ε) p).trans_lt
    ((mul_lt_mul_of_pos_right (h₁.trans h₂) hd).trans_le he)

example : ∃ ρ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε →
    ∃ l : List Bool,
      l.length ≤ 8 * ⌈Real.log (2 * ρ / dist (seed ε) p) / Real.log (3 / 2)⌉₊ ∧
        ρ ≤ dist (forwardWord left.turn right.turn l (seed ε))
          (forwardWord left.turn right.turn l p) :=
  exists_logarithmic_escape

#print axioms hasFDerivAt_left
#print axioms hasFDerivAt_right
#print axioms hasFDerivAt_step
#print axioms derivative_coords
#print axioms exists_expansion
#print axioms same_budget
#print axioms exists_escape
#print axioms exists_logarithmic_escape
#print axioms pure_bound
#print axioms log_length_le_of_separation
#print axioms pure_length_le_of_separation

end SwitchGrowthChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateCode
import Mathlib.Tactic

/-! # Conditional correction of the reflected code -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss.Examples LossCirculation

/-- Project off the two occupied orthogonal sectors. -/
def complement : Matrix (Fin 27) (Fin 27) ℂ := 1 - ∑ b, sector b * (sector b)ᴴ

theorem complement_sector (b : Bool) : complement * sector b = 0 := by
  cases b <;> simp [complement, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_assoc, sector_gram]

theorem complement_gram : complementᴴ * complement = complement := by
  have hc : complementᴴ = complement := by simp [complement, conjTranspose_mul]
  rw [hc]
  conv_lhs => rhs; unfold complement
  simp [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, complement_sector]

/-- Decode the two sectors and undo the logical swap according to the
guessed route. The remaining branches complete the map on unused inputs. -/
def correct (g : Bool) : Bool ⊕ Fin 27 → Matrix (Fin 10) (Fin 27) ℂ :=
  Sum.elim (fun b ↦ shift (g && b) * (sector b)ᴴ)
    (fun y ↦ Matrix.single (0 : Fin 10) y (1 : ℂ) * complement)

theorem correct_complete (g : Bool) : ∑ d, (correct g d)ᴴ * correct g d = 1 := by
  have hu (b : Bool) : (correct g (.inl b))ᴴ * correct g (.inl b) = sector b * (sector b)ᴴ := by
    simp only [correct, Sum.elim_inl, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shift _)ᴴ, shift_gram, Matrix.one_mul]
  have hs : ∑ y, (correct g (.inr y))ᴴ * correct g (.inr y) = complement := by
    let B (y : Fin 27) : Matrix (Fin 10) (Fin 27) ℂ := Matrix.single 0 y 1
    have hb : ∑ y, (B y)ᴴ * B y = 1 := by
      simpa [B, conjTranspose_single, single_mul_single_same] using
        (Matrix.sum_single_one (m := Fin 27) (α := ℂ))
    calc
      _ = complementᴴ * (∑ y, (B y)ᴴ * B y) * complement := by
        simp only [correct, Sum.elim_inr, B, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_assoc]
      _ = _ := by rw [hb, Matrix.mul_one, complement_gram]
  rw [Fintype.sum_sum_type, hs]
  simp only [hu, complement]
  abel

/-- The only occupied composite is correct except for the last sector of
a wrong guess. That composite is the logical transposition. -/
theorem correct_blocks (r g b : Bool) (d : Bool ⊕ Fin 27) :
    correct g d * (lossBranch (lost r) (kept r) b * encoder) =
      if d = Sum.inl b then amplitude • shift ((r != g) && b) else 0 := by
  rw [packed, Matrix.mul_smul]
  cases d with
  | inl c =>
    rw [correct, Sum.elim_inl, Matrix.mul_assoc, ← Matrix.mul_assoc (sector c)ᴴ,
      sector_gram]
    by_cases h : c = b
    · subst c
      cases r <;> cases g <;> cases b <;> simp [shift_self, shift_false]
    · simp [h]
  | inr y =>
    rw [correct, Sum.elim_inr, Matrix.mul_assoc, ← Matrix.mul_assoc complement, complement_sector]
    simp

/-- The trace score out of 100 for a guess, before averaging over the route. -/
theorem score (r g : Bool) :
    ∑ b, ∑ i, ‖(correct g i * (lossBranch (lost r) (kept r) b * encoder)).trace‖ ^ 2 =
      if r = g then 100 else 82 := by
  have h (b : Bool) :
      ∑ i, ‖(correct g i * (lossBranch (lost r) (kept r) b * encoder)).trace‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(shift ((r != g) && b)).trace‖ ^ 2 := by
    rw [Finset.sum_eq_single (Sum.inl b)]
    · rw [correct_blocks, ite_eq_left rfl, trace_smul, smul_eq_mul, norm_mul, mul_pow, amplitude_sq]
    · intro i _ hi
      simp [correct_blocks, hi]
    · simp
  simp only [h, Fintype.sum_bool]
  cases r <;> cases g <;> norm_num [shift_false, shift_true_trace]

end TDCSG.Physics.MarkerRate

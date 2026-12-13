/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Gaussian
public import TDCSG.Tensor.Code

/-!
# Gaussian cuts for translated abelian codes

The logarithmic rank is computed using the cardinalities of the code and
its projections. No choice of coset representative affects the value.
-/

@[expose] public section

open MeasureTheory Real

namespace TDCSG.Tensor

noncomputable section

variable {F : Type*} [Fintype F] {D : F → Type*} [∀ x, AddCommGroup (D x)]
  [∀ x, Fintype (D x)] (z : F → ℂ) (C : AddSubgroup (∀ x, D x)) (d : ∀ x, D x)

/-- Logarithm of the number of states crossing a cut. -/
def codeLogRank (U : Set F) : ℝ :=
  logb 2 ((Nat.card (projection C U).range : ℝ) * Nat.card (projection C Uᶜ).range / Nat.card C)

theorem logRank_codeTensor (U : Set F) : logRank (codeTensor C d) U = codeLogRank C U := by
  classical
  have hc : 0 < (Nat.card C : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  unfold codeLogRank logRank
  rw [← Nat.cast_mul, ← rank_codeTensor C d U, Nat.cast_mul, mul_div_cancel_right₀ _ hc.ne']

/-- The angular cut value of an abelian code coset as a normalized Gaussian
integral of projected cardinalities. -/
theorem gaussian_code_formula :
    cutValue z (codeTensor C d) =
      √(2 * π) / 2 * ∫ g : ℂ, gaussianDensity g * ∫ h, codeLogRank C (gaussianAbove z g h) := by
  rw [← gaussianCut_eq_cutValue, gaussianCut]
  simp_rw [logRank_codeTensor]

theorem cutValue_code_translate (e : ∀ x, D x) :
    cutValue z (codeTensor C d) = cutValue z (codeTensor C e) := by
  rw [gaussian_code_formula, gaussian_code_formula]

end

end TDCSG.Tensor

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.LoopSelector
public import TDCSG.Physics.CyclicSelectorPhase
import Mathlib.Tactic.FinCases

/-!
# A flagged triangle for the adjoint-tested selector

The flags attenuate the pair magnitudes to one half or less and retain the
oriented loop amplitude in the triangle product. Strict ordering in reduced
Fourier coordinates then applies at a known input magnitude.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.Holography.LoopSelector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The three phase-preserving left labels. -/
def triangleLabels (X Y : H) (phase : ℂ) : Fin 3 → Flags H
  | 0 => (Real.sqrt 2 : ℂ)⁻¹ • flags X 0 X
  | 1 => (Real.sqrt 2 : ℂ)⁻¹ • flags (phase • Y) X 0
  | 2 => (Real.sqrt 2 : ℂ)⁻¹ • flags 0 Y Y

private theorem inverse_sqrt_two_sq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Each left triangle label is unit, even when an overlap vanishes. -/
theorem triangle_unit {X Y : H} {phase : ℂ}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1) (j : Fin 3) :
    ⟪triangleLabels X Y phase j, triangleLabels X Y phase j⟫_ℂ = 1 := by
  have hZ : ‖phase • Y‖ = 1 := by rw [norm_smul, hphase, hY, mul_one]
  have hXX : ⟪X, X⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hX]
  have hYY : ⟪Y, Y⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hY]
  have hZZ : ⟪phase • Y, phase • Y⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hZ]
  fin_cases j <;>
    simp only [triangleLabels, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      inner_flags, inner_zero_right, zero_add, add_zero, hXX, hYY, hZZ] <;>
    rw [← mul_assoc, ← pow_two, inverse_sqrt_two_sq] <;> ring

/-- The oriented edges of the flag triangle each receive one overlap contribution. -/
theorem triangle_edges (X Y : H) (phase : ℂ) :
    ⟪triangleLabels X Y phase 0, triangleLabels X Y phase 1⟫_ℂ = phase * ⟪X, Y⟫_ℂ / 2 ∧
    ⟪triangleLabels X Y phase 1, triangleLabels X Y phase 2⟫_ℂ = ⟪X, Y⟫_ℂ / 2 ∧
    ⟪triangleLabels X Y phase 2, triangleLabels X Y phase 0⟫_ℂ =
      (starRingEnd ℂ) ⟪X, Y⟫_ℂ / 2 := by
  have hyx : ⟪Y, X⟫_ℂ = (starRingEnd ℂ) ⟪X, Y⟫_ℂ :=
    (inner_conj_symm (𝕜 := ℂ) Y X).symm
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [triangleLabels, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      inner_flags, inner_zero_left, inner_zero_right, zero_add, add_zero, hyx] <;>
    rw [← mul_assoc, ← pow_two, inverse_sqrt_two_sq] <;> ring

/-- The triangle product keeps the orientation of the amplitude under phase control. -/
theorem triangle_product (X Y : H) (phase : ℂ) :
    let u := triangleLabels X Y phase
    ⟪u 0, u 1⟫_ℂ * ⟪u 1, u 2⟫_ℂ * ⟪u 2, u 0⟫_ℂ =
      phase * ⟪X, Y⟫_ℂ * (‖⟪X, Y⟫_ℂ‖ : ℂ) ^ 2 / 8 := by
  dsimp only
  obtain ⟨h₀, h₁, h₂⟩ := triangle_edges X Y phase
  rw [h₀, h₁, h₂, ← Complex.mul_conj']
  ring

/-- Equality of optimal reduced adjoint errors at the same pair magnitude
determines the real triangle product in the half disk. -/
theorem triangle_real_eq_of_optima {z w : ℂ} {E : ℝ}
    (hz : ‖z‖ ≤ 1 / 2) (hm : ‖z‖ = ‖w‖)
    (he : CyclicSelector.Optimum z E) (hf : CyclicSelector.Optimum w E) :
    (z ^ 3).re = (w ^ 3).re := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    exact (lt_irrefl E) (CyclicSelector.phase_order (hm ▸ hz) hm.symm h hf he)
  · apply le_of_not_gt
    intro h
    exact (lt_irrefl E) (CyclicSelector.phase_order hz hm h he hf)

end TDCSG.Physics.Holography.LoopSelector

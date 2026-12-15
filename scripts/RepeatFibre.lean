/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.RepeatFibre

/-! Downstream controls for the repeated-weight rational level. -/

open Fintype
open TDCSG.Physics TDCSG.Physics.RepeatFibre TDCSG.Physics.SingleRepeat
open TDCSG.Physics.TorsionSigned TDCSG.Physics.MixtureRecovery
open TDCSG.Physics.Tetrahedron (Colour)

namespace RepeatFibreChecks

/-- The primitive reference direction realizes the first certified norm case. -/
theorem reference_onLevel : OnLevel 1 1 := by
  apply (onLevel_iff_normCases (by decide) (by decide) (by decide)).mpr
  exact Or.inl ⟨1, 1, by decide, by decide⟩

/-- The repeated direction satisfies the first system and is excluded from
the primitive nontrivial progression by its equality of inputs. -/
theorem diagonal_solution :
    Solution 2 3 1 1 1 1 ∧ ¬ PrimitiveNontrivial 1 1 1 := by
  norm_num [Solution, PrimitiveNontrivial]

/-- The second system has the degenerate modular control with base zero. -/
theorem zero_base_control :
    (1 : ℤ) ^ 17 + (-1 : ℤ) ^ 17 = 4374 * (0 : ℤ) ^ 17 ∧
      (1 : ℤ) ^ 34 + (1 : ℤ) ^ 17 * (-1 : ℤ) ^ 17 + (-1 : ℤ) ^ 34 = (1 : ℤ) ^ 17 ∧
      ¬ Solution 4374 1 1 (-1) 0 1 := by
  norm_num [Solution]

/-- The non-reference direction from the real control fails both norm cases. -/
theorem other_direction_offLevel : ¬ OnLevel 1 2 := by
  rw [onLevel_iff_normCases (by decide) (by decide) (by decide)]
  rintro (⟨_, B, _, hB⟩ | ⟨A, _, hA, _⟩)
  · change 7 = 3 * B ^ 17 at hB
    omega
  · change 6 = 4374 * A ^ 17 at hA
    omega

/-- The known rational contrast between the two readings costs seventeen graph factors. -/
theorem contrast_cost (n : ℕ) :
    (∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E),
      card E ≤ n ∧ ∃ g : E → V × V, gap g (Fin 3) reference ≠ gap g (Fin 3) (weights 1 2 1)) ↔
      17 ≤ n := by
  rw [separates_weights_iff (Fin 3) _ _ total_reference (total_weights _ _ _)
    triple_reference_ne_zero]
  norm_num [invariant_weights, form, product, SingleRepeat.norm]
  omega

/-- A zero-total mixture with a missing weight has every calibrated gap
through degree seventeen equal to zero. -/
theorem missing_colour_gap (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    {g : E → V × V} (hn : card E ≤ 17) :
    gap g (Fin 3) (weights 1 0 1) = 0 := by
  have h := gap_factor g (Fin 3) (weights 1 0 1) (total_weights _ _ _) hn
  norm_num [invariant_weights, form, product] at h
  exact h

/-- Exact conditional recovery through the public graph interface. -/
example (hp : ProgressionTheorem) (hs : SquareTheorem) {w : Colour → ℚ} (hw : total w = 0) :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E],
      card E ≤ 17 → ∀ g : E → V × V, gap g (Fin 3) w = gap g (Fin 3) reference) ↔
      SameWeights w reference :=
  all_gaps_iff_sameWeights hp hs (Fin 3) hw

#print axioms onLevel_iff_normCases
#print axioms split_product
#print axioms not_split_coefficients
#print axioms dvd_sub_powers_103
#print axioms dvd_z_103
#print axioms systems_of_onLevel
#print axioms progression_of_solution
#print axioms square_of_solution
#print axioms direction_eq_of_theorems
#print axioms sameWeights_of_theorems
#print axioms all_gaps_iff_sameWeights
#print axioms collision_iff_residual
#print axioms graph_collision_iff_residual
#print axioms separates_reference_iff
#print axioms contrast_cost

end RepeatFibreChecks

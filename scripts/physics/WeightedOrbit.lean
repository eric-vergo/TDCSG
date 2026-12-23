/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.WeightedOrbit
import Mathlib.Tactic

/-!
# Exact controls for two weighted cuts
-/

open TDCSG.Physics.WeightedOrbit

#print axioms slice
#print axioms postselection
#print axioms variableOrbit
#print axioms commonImage
#print axioms operatorBound

-- Two identical scalar slices attain the bound at a nontrivial success probability.
example : (2 : ℝ) * (1 / 2) * Real.sqrt 4 ≤ Fintype.card (Fin 2) := by
  apply postselection (fun _ : Fin 2 ↦ 1 / 2) (fun _ : Unit ↦ 1)
    (fun (_ : Fin 2) _ _ ↦ 1 / 4)
  all_goals norm_num [Fin.sum_univ_two]

example : (2 : ℝ) * (1 / 2) * Real.sqrt 4 = Fintype.card (Fin 2) := by
  norm_num

-- One exceptional slice has a stabilizer of order four.
example : (1 : ℝ) * 1 ≤ ∑ z : Fin 2, 1 / Real.sqrt (if z = 0 then 1 else 4) := by
  apply variableOrbit (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1)
    (fun (z : Fin 2) _ _ ↦ if z = 0 then 3 / 4 else 1 / 4)
  all_goals norm_num [Fin.forall_fin_two, Fin.sum_univ_two]

noncomputable section

private abbrev Space := EuclideanSpace ℂ (Fin 4)

private def flat : Space := WithLp.toLp 2 (fun _ ↦ 1 / 2)

private theorem flat_unit : ‖flat‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [flat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]

private def row : Space →ₗ[ℂ] (Unit → Unit → ℂ) where
  toFun v _ _ := inner ℂ flat v
  map_add' v w := by ext; simp [inner_add_right]
  map_smul' r v := by ext; simp [inner_smul_right]

private theorem row_bound (v : Space) :
    weightedSq (fun _ ↦ 1) (row v) ≤ 1 / (1 * 1) * ‖v‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) flat v
  rw [flat_unit, one_mul] at h
  simpa [weightedSq, row] using pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem row_basis (g : Fin 4) :
    row (EuclideanSpace.basisFun (Fin 4) ℂ g) = fun _ _ ↦ 1 / 2 := by
  ext
  norm_num [row, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, flat]
  change ((starRingEnd ℂ) 2)⁻¹ = 1 / 2
  rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, one_div]

-- A change of basis mixing all four coordinates preserves every row entry.
private def rotated (g : Fin 4) := flat - EuclideanSpace.basisFun (Fin 4) ℂ g

private theorem rotated_orthonormal : Orthonormal ℂ rotated := by
  rw [orthonormal_iff_ite]
  intro g h
  have hf : inner ℂ flat flat = 1 := by rw [inner_self_eq_norm_sq_to_K, flat_unit]; simp
  have hr (k : Fin 4) : inner ℂ flat (EuclideanSpace.basisFun (Fin 4) ℂ k) = 1 / 2 :=
    congrFun (congrFun (row_basis k) ()) ()
  have hl : inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ g) flat = 1 / 2 := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp [flat]
  simp only [rotated, inner_sub_left, inner_sub_right, hf, hr, hl,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal]
  ring

private theorem rotated_image (g : Fin 4) : row (rotated g) = fun _ _ ↦ 1 / 2 := by
  rw [rotated, map_sub, row_basis]
  ext
  change inner ℂ flat flat - 1 / 2 = 1 / 2
  rw [inner_self_eq_norm_sq_to_K, flat_unit]
  norm_num

-- The normalized constant state on four points. Both flattenings are the very same row.
example : (1 : ℝ) * 1 * Real.sqrt (Fintype.card (Fin 4)) ≤ Fintype.card (Fin 4) := by
  refine operatorBound (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1)
    (fun (_ : Fin 4) _ _ (_ : Unit) ↦ 1 / 2) (by simp) (by simp) (by simp) (by simp)
    zero_lt_one zero_lt_one ?_ row row row_bound row_bound ?_ ?_
  · norm_num [Fin.sum_univ_four]
  · exact fun z _ ↦ ⟨_, (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.norm_eq_one z,
      row_basis z⟩
  · exact fun _ _ ↦ ⟨rotated, rotated_orthonormal, rotated_image⟩

-- Repeating a fixed input four times leaves the operator norm unchanged.
example : ¬ Orthonormal ℂ (fun _ : Fin 4 ↦ flat) ∧
    1 / (Fintype.card (Fin 4) : ℝ) < weightedSq (fun _ ↦ 1) (row flat) := by
  have hi : inner ℂ flat flat = 1 := by rw [inner_self_eq_norm_sq_to_K, flat_unit]; simp
  constructor
  · intro h
    have h' := orthonormal_iff_ite.mp h 0 1
    norm_num [hi, flat_unit] at h'
  · norm_num [weightedSq, row, flat_unit]

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexDetector
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Three matched sectors

The right labels form the standard orthonormal basis. The left labels lift a
regular triangle off the perpendicular plane. All coordinates are real, while
amplitudes and measurement entries may be complex.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.Holography.SimplexDetector.Three

/-- Standard orthonormal right labels. -/
def basis (i : Fin 3) : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single i 1

/-- Unit vectors at angles `0`, `2π/3`, `4π/3` in the last two coordinates. -/
def triangle : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => basis 1
  | 1 => (-(1 / 2) : ℂ) • basis 1 + ((Real.sqrt 3 : ℂ) / 2) • basis 2
  | 2 => (-(1 / 2) : ℂ) • basis 1 - ((Real.sqrt 3 : ℂ) / 2) • basis 2

/-- The common-overlap family including the planar and coincident limits. -/
def left (r : ℝ) := state (Real.sqrt ((1 + 2 * r) / 3))
  (Real.sqrt (2 * (1 - r) / 3)) (basis 0) triangle

theorem orthonormal : Orthonormal ℂ basis := EuclideanSpace.orthonormal_single

private theorem basis_inner (i j : Fin 3) :
    ⟪basis i, basis j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal i j

theorem frame : Frame 2 (basis 0) triangle := by
  refine ⟨le_rfl, by norm_num, by rw [basis_inner, ite_eq_left rfl], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [triangle, inner_add_right, inner_sub_right, inner_smul_right,
      basis_inner]
  · intro i j
    have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    fin_cases i <;> fin_cases j <;>
      simp only [triangle, inner_add_right, inner_add_left, inner_sub_right, inner_sub_left,
        inner_smul_left, inner_smul_right, basis_inner] <;>
      norm_num [map_ofNat] <;> first | linear_combination h / 4 | linear_combination -h / 4
  · rw [Fin.sum_univ_three, triangle, triangle, triangle]
    module

/-- The exact least squared error for three sectors, including both endpoints. -/
theorem optimal (r : ℝ) (hr : -1 / 2 ≤ r) (hr' : r ≤ 1) :
    IsLeast {E | Realizable (left r) basis E} (optimum 2 r) := by
  simpa only [left, show (2 : ℝ) + 1 = 3 by norm_num] using
    frame.optimal_record hr hr' orthonormal

theorem planar_limit : IsLeast {E | Realizable (left (-1 / 2)) basis E} (1 / 9) := by
  convert optimal (-1 / 2) le_rfl (by norm_num) using 1
  norm_num [optimum]

theorem coincident_limit : IsLeast {E | Realizable (left 1) basis E} (4 / 9) := by
  convert optimal 1 (by norm_num) le_rfl using 1
  norm_num [optimum]

theorem orthogonal : IsLeast {E | Realizable (left 0) basis E} 0 := by
  convert optimal 0 (by norm_num) (by norm_num) using 1
  norm_num [optimum]

theorem negative : IsLeast {E | Realizable (left (-1 / 4)) basis E} (1 / 36) := by
  convert optimal (-1 / 4) (by norm_num) (by norm_num) using 1
  norm_num [optimum]

theorem positive : IsLeast {E | Realizable (left (17 / 20)) basis E} (13 / 45) := by
  convert optimal (17 / 20) (by norm_num) (by norm_num) using 1
  have hp : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht : root 2 3 = 1 := by
    have h : Real.sqrt 49 = 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [root, h]
  norm_num [optimum, hp, ht, curved, mul_pow, Real.sq_sqrt]

open scoped TensorProduct

/-- Without positivity, three symmetric operators summing to the identity beat the
optimum for positive measurements at overlap `17/20`. -/
theorem strict_improvement :
    ¬Realizable (left (17 / 20)) basis (41 / 144) ∧
    ∃ F : Fin 3 → EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3),
      (∀ i, (F i).IsSymmetric) ∧ (∑ i, F i) = 1 ∧
      ∀ i (c : Fin 3 → ℂ),
        ‖TensorProduct.map (F i) LinearMap.id (record (left (17 / 20)) basis c) -
          c i • (left (17 / 20) i ⊗ₜ[ℂ] basis i)‖ ^ 2 ≤
          41 / 144 * ‖record (left (17 / 20)) basis c‖ ^ 2 := by
  constructor
  · intro h
    exact (by norm_num : ¬(13 / 45 : ℝ) ≤ 41 / 144) (positive.2 h)
  let b := Real.sqrt (1 / 10)
  have hb : b ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  have h₁ : Real.sqrt (9 / 10) = 3 * b := by
    have h₉ : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold b
    rw [← h₉, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hl : left (17 / 20) = state (3 * b) b (basis 0) triangle := by
    unfold left
    norm_num [h₁, b]
  have hn : (3 * b) ^ 2 + b ^ 2 = 1 := by linear_combination 10 * hb
  have hr : 2 * (17 / 20) = (2 + 1) * (3 * b) ^ 2 - 1 := by linear_combination -27 * hb
  have hs : axis 2 (3 * b) b (5 / 4) ^ 2 + planar 2 (3 * b) b (5 / 4) 1 ^ 2 = 41 / 16 := by
    unfold axis planar
    linear_combination 205 * hb / 8
  have hw : wrong 2 (3 * b) b (5 / 4) 1 ≤ 41 / 16 := by
    unfold wrong axis
    linarith
  obtain ⟨F, hF, hsum, hcol⟩ := frame.symmetric_family hs hw
  rw [hl]
  refine ⟨F, hF, hsum, (bounds_iff (frame.common hn hr) orthonormal F).mpr ?_⟩
  norm_num at hcol
  exact hcol

end TDCSG.Physics.Holography.SimplexDetector.Three

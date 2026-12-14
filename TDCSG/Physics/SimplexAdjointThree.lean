/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexAdjoint
public import TDCSG.Physics.SimplexDetectorThree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Three labels with and without the adjoint constraint

The symmetric optimum at overlap `17/20` improves the explicit symmetric
witness and is strictly below the sharp positive error.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.Holography.SimplexDetector.Adjoint

open Three

private theorem common_three {r : ℝ} (hr : -1 / 2 ≤ r) (hr' : r ≤ 1) :
    Common (Three.left r) r := by
  obtain ⟨hn, hw, _⟩ := weights le_rfl hr hr'
  simpa only [Three.left, show (2 : ℝ) + 1 = 3 by norm_num] using frame.common hn hw

/-- Exact three-label error for both ambient action tests. -/
theorem three (r : ℝ) (hr : -1 / 2 ≤ r) (hr' : r ≤ 1) :
    IsLeast {E | Tested (Three.left r) basis E} (value 2 r) :=
  optimal_tested le_rfl (by norm_num) hr hr' (common_three hr hr') orthonormal

/-- The exact error improves on the trial pair `(5/4, 1)`. -/
theorem three_positive :
    IsLeast {E | Tested (Three.left (17 / 20)) basis E}
      (289 * (19 - Real.sqrt 37) / 14580) ∧
    289 * (19 - Real.sqrt 37) / 14580 < 41 / 144 ∧
    41 / 144 < (13 / 45 : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)
  refine ⟨?_, ?_, by norm_num⟩
  · convert three (17 / 20) (by norm_num) (by norm_num) using 1
    have h : Real.sqrt (37 / 10) * Real.sqrt (1 / 10) = Real.sqrt 37 / 10 := by
      rw [← Real.sqrt_mul (by norm_num)]
      rw [show 37 / 10 * (1 / 10 : ℝ) = 37 / 10 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hd : (Real.sqrt (37 / 10) + Real.sqrt (1 / 10)) ^ 2 =
        (19 + Real.sqrt 37) / 5 := by
      rw [add_sq, mul_assoc, h, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      ring
    unfold value amplitude
    rw [show 2 + 2 * (2 - 1) * (17 / 20 : ℝ) = 37 / 10 by norm_num,
      show 2 * (1 - 17 / 20 : ℝ) / (2 + 1) = 1 / 10 by norm_num, show (2 : ℝ) - 1 = 1 by
        norm_num, one_mul, div_pow, hd]
    field_simp
    nlinarith only [hs]
  · have : 6 < Real.sqrt 37 := by nlinarith [Real.sqrt_nonneg 37]
    linarith

/-- For the same three labels, testing only the map permits exact selection. -/
theorem three_exact :
    ∃ F : Fin 3 → EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3),
      (∑ i, F i) = 1 ∧ Acts (Three.left (17 / 20)) basis F 0 :=
  exact_without_adjoint (k := 2) (r := 17 / 20) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (common_three (by norm_num) (by norm_num)) orthonormal

/-- Negative interior overlaps have the same strict gap. -/
theorem three_negative :
    value 2 (-1 / 4) < 1 / 36 ∧
    ¬Realizable (Three.left (-1 / 4)) basis (value 2 (-1 / 4)) := by
  have h := strict_gap (k := 2) (r := -1 / 4) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [show optimum 2 (-1 / 4) = 1 / 36 by norm_num [optimum]] at h
  exact ⟨h, fun hh ↦ h.not_ge (Three.negative.2 hh)⟩

/-- The same action test reaches both singular limits. -/
theorem three_limits :
    IsLeast {E | Tested (Three.left (-1 / 2)) basis E} (1 / 9) ∧
    IsLeast {E | Tested (Three.left 0) basis E} 0 ∧
    IsLeast {E | Tested (Three.left 1) basis E} (4 / 9) := by
  have h := three (-1 / 2) le_rfl (by norm_num)
  have hz := three 0 (by norm_num) (by norm_num)
  have h' := three 1 (by norm_num) le_rfl
  rw [value_left le_rfl] at h
  rw [value_right le_rfl] at h'
  rw [show 1 / ((2 : ℝ) + 1) ^ 2 = 1 / 9 by norm_num] at h
  rw [show value 2 0 = 0 by simp [value, amplitude]] at hz
  norm_num at h'
  exact ⟨h, hz, h'⟩

end TDCSG.Physics.Holography.SimplexDetector.Adjoint

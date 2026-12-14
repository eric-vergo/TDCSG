/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.OverlapMono
import TDCSG.SmallRadii
import Mathlib.Tactic.FinCases

/-!
# A closed thirteen-site trap at orders three and four

The common overlap contains the first real site. Every permitted turn
on the listed sites stays on the list.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical
open scoped Real

namespace TDCSG.CriticalRadius.PlanarRank

private noncomputable def site : Fin 13 → ℂ :=
  let t := √3
  ![⟨1 - 2 * t, 0⟩, ⟨1 + 2 * t, 0⟩, ⟨-5, 0⟩,
    ⟨t - 2, 3 - t⟩, ⟨t - 2, t - 3⟩, ⟨1, 2 * t⟩, ⟨1, -2 * t⟩,
    ⟨4 - t, 3 - t⟩, ⟨4 - t, t - 3⟩, ⟨2 * t - 5, 2 * t⟩, ⟨2 * t - 5, -2 * t⟩,
    ⟨-2 - t, 3 * t - 3⟩, ⟨-2 - t, 3 - 3 * t⟩]

private theorem factor_three :
    exp (-(2 * π * I / (3 : ℕ))) = ⟨-1 / 2, -√3 / 2⟩ := by
  rw [show -(2 * (π : ℂ) * I / (3 : ℕ)) = ((-(2 * (π / 3)) : ℝ) : ℂ) * I by
    push_cast; ring]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  · rw [exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_two_mul, Real.sin_pi_div_three,
      Real.cos_pi_div_three]
    ring

private theorem factor_four : exp (-(2 * π * I / (4 : ℕ))) = -I := by
  rw [show -(2 * (π : ℂ) * I / (4 : ℕ)) = -π / 2 * I by push_cast; ring]
  exact exp_neg_pi_div_two_mul_I

private theorem bounds : 1.73 < √3 ∧ √3 < 1.733 := by
  rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem seed : site 0 ∈ overlap 4.28 := by
  constructor <;> apply mem_closedBall.mpr <;>
    rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4.28), dist_sq_eq_re_im] <;>
    norm_num [site, leftCenter, rightCenter] <;>
    nlinarith only [bounds.1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

set_option maxHeartbeats 1600000 in
-- Check the thirteen algebraic coordinate pairs and inactive tests together.
private theorem left_turn (i : Fin 13) (hi : site i ∈ closedBall leftCenter 4.28) :
    rotation 3 leftCenter (site i) ∈ range site := by
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  by_cases h : i = 1
  · subst i
    have hs := (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4.28)).mpr (mem_closedBall.mp hi)
    rw [dist_sq_eq_re_im] at hs
    norm_num [site, leftCenter] at hs
    exfalso
    nlinarith only [hs, bounds.1, ht]
  refine ⟨(![3, 1, 5, 4, 0, 6, 2, 10, 12, 8, 11, 7, 9] : Fin 13 → Fin 13) i, ?_⟩
  rw [rotation, factor_three]
  fin_cases i <;> first
    | exact (h rfl).elim
    | apply Complex.ext <;> norm_num [site, leftCenter, mul_re, mul_im] <;> nlinarith only [ht]

set_option maxHeartbeats 1600000 in
-- Check the thirteen algebraic coordinate pairs and inactive tests together.
private theorem right_turn (i : Fin 13) (hi : site i ∈ closedBall rightCenter 4.28) :
    rotation 4 rightCenter (site i) ∈ range site := by
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs := (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4.28)).mpr (mem_closedBall.mp hi)
  rw [dist_sq_eq_re_im] at hs
  refine ⟨(![5, 6, 2, 7, 3, 1, 0, 8, 4, 9, 10, 11, 12] : Fin 13 → Fin 13) i, ?_⟩
  rw [rotation, factor_four]
  fin_cases i <;> apply Complex.ext <;>
    norm_num [site, rightCenter] at hs <;>
    norm_num [site, rightCenter, mul_re, mul_im] <;>
    nlinarith only [hs, ht, bounds.2]

/-- The closed overlap at radius `107/25` still has a finite orbit. -/
theorem trap_three_four : 4.28 < overlapSuperRadius 3 4 := by
  by_contra! he
  have ha : Admissible 3 4 := by unfold Admissible; decide
  have hf := finite_range site
  apply ((allInfinite_overlap_iff ha).mpr he).2 _ seed
  refine hf.subset (orbit_subset (mem_range_self 0)
    (diskPerm_mem_preserving_of_finite hf ?_) (diskPerm_mem_preserving_of_finite hf ?_))
  · rintro _ ⟨i, rfl⟩
    exact left_turn i
  · rintro _ ⟨i, rfl⟩
    exact right_turn i

end TDCSG.CriticalRadius.PlanarRank

end

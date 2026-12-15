/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingeSpinMasks
import Mathlib.Tactic.FinCases

/-! # The six sites at orders four and three, radius two -/

@[expose] public section

open Complex Equiv Metric TDCSG.Family
open scoped Real

namespace TDCSG.Physics.HingeSpin

open SpinMask

/-- The four left sites start at zero and follow the positive disk word.
Labels four and five are the first and second positive right images of zero. -/
noncomputable def site43 : Fin 6 → ℂ :=
  ![0, -1 - I, -2, -1 + I, ⟨3 / 2, √3 / 2⟩, ⟨3 / 2, -√3 / 2⟩]

/-- The right step fixes the three unmarked left sites. The left step fixes both parked sites. -/
def turn43 (b : Bool) : Perm (Fin 6) :=
  if b then
    ⟨![4, 1, 2, 3, 5, 0], ![5, 1, 2, 3, 0, 4], by decide, by decide⟩
  else
    ⟨![1, 2, 3, 0, 4, 5], ![3, 0, 1, 2, 4, 5], by decide, by decide⟩

private def active43 (b : Bool) (i : Fin 6) : Bool :=
  if b then i == 0 || 4 ≤ i.val else i.val < 4

private def distSq43 (b : Bool) (i : Fin 6) : ℝ :=
  if b then ![1, 5, 9, 5, 1, 1] i else ![1, 1, 1, 1, 7, 7] i

private theorem dist_sq43 (b : Bool) (i : Fin 6) :
    dist (site43 i) (center b) ^ 2 = distSq43 b i := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  cases b <;> fin_cases i <;> rw [dist_sq_eq_re_im] <;>
    norm_num [site43, center, distSq43, leftCenter, rightCenter] <;> nlinarith only [hs]

private theorem active43_iff (b : Bool) (i : Fin 6) :
    dist (site43 i) (center b) < 2 ↔ active43 b i := by
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq43]
  cases b <;> fin_cases i <;> norm_num [distSq43, active43]

theorem site43_injective : Function.Injective site43 := by
  intro i j h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have ht : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (norm_num [site43] at hre; done)
    | norm_num [site43] at him
  all_goals linarith only [him, ht]

private theorem factor_three :
    exp (-(2 * π * I / (3 : ℕ))) = ⟨-1 / 2, -√3 / 2⟩ := by
  let t : ℝ := -(π / 3)
  have h : exp ((t : ℂ) * I) = ⟨1 / 2, -√3 / 2⟩ := by
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re]
      change Real.cos (-(π / 3)) = 1 / 2
      rw [Real.cos_neg, Real.cos_pi_div_three]
    · rw [exp_ofReal_mul_I_im]
      change Real.sin (-(π / 3)) = -√3 / 2
      rw [Real.sin_neg, Real.sin_pi_div_three, neg_div]
  rw [show -(2 * (π : ℂ) * I / (3 : ℕ)) = (t : ℂ) * I + (t : ℂ) * I by
    simp only [t, ofReal_neg, ofReal_div, ofReal_ofNat]; ring, exp_add, h]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;> norm_num [mul_re, mul_im] <;> nlinarith only [hs]

private theorem factor_four : exp (-(2 * π * I / (4 : ℕ))) = -I := by
  convert exp_neg_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

theorem step43 (b : Bool) (i : Fin 6) :
    (gate 4 3 2 b).1 (site43 i) = site43 (turn43 b i) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have htest : site43 i ∈ closedBall (center b) 2 ↔ active43 b i := by
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq43]
    cases b <;> fin_cases i <;> norm_num [distSq43, active43]
  rw [gate_fst (by norm_num : (0 : ℝ) ≤ 2), diskPerm_apply]
  rw [diskRotation, htest]
  cases b <;> fin_cases i <;> simp only [turn43, Bool.false_eq_true, ite_false, ite_true] <;>
    norm_num [active43] <;> first
    | rw [rotation, factor_three]
      apply Complex.ext <;> norm_num [site43, center, rightCenter, mul_re, mul_im] <;>
        nlinarith only [hs]
    | rw [rotation, factor_four]
      apply Complex.ext <;> norm_num [site43, center, leftCenter, mul_re, mul_im]

/-- All six sites are distinct, strictly off both rims, and closed under the
actual positive and inverse disk turns. Only zero is active in both disks. -/
noncomputable def register43 : Register (Fin 6) 4 3 2 where
  site := site43
  injective := site43_injective
  radius_pos := by norm_num
  joint := 0
  turn := turn43
  step := step43
  clear b i h := by
    have hs := dist_sq43 b i
    rw [h] at hs
    cases b <;> fin_cases i <;> norm_num [distSq43] at hs
  cover i := by
    simp only [active43_iff]
    fin_cases i <;> decide
  overlap i := by
    simp only [active43_iff]
    fin_cases i <;> decide
  reachable b i h := by
    have hg : ∀ b i, active43 b i → ∃ k : Fin 4, (turn43 b ^ k.val) (0 : Fin 6) = i := by
      decide
    obtain ⟨k, hk⟩ := hg b i ((active43_iff b i).mp h)
    exact ⟨k.val, hk⟩
  card_active b := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ active43_iff b i),
      Nat.card_eq_fintype_card]
    cases b <;> decide

/-- In multiplication order this is a right full turn times the left full
turn and its pullback through one positive right step. -/
def parkedWord43 : Word := [(true, 3), (false, 4)] ++ test false 4 [(true, 1)]

/-- The word fixes the entire plane and negates just the first parked fibre
among the six sites. -/
theorem parked_singleton43 : Realizes register43 parkedWord43 {4} := by
  have hright := signs_full register43 true
  have hleft := signs_full register43 false
  have hp := signs_test register43 false [(true, 1)] (turn43 true) (by
    simpa [register43] using register43.step_zpow true 1)
  change Signs register43 parkedWord43 (fun i ↦ i ∈ ({4} : Finset (Fin 6)))
  refine ((hright.xor hleft).xor hp).congr ?_
  intro i
  change ((dist (site43 i) (center true) < 2 ↔ ¬ dist (site43 i) (center false) < 2)
    ↔ ¬ dist (site43 (turn43 true i)) (center false) < 2) ↔ i ∈ ({4} : Finset (Fin 6))
  simp only [active43_iff]
  revert i
  decide

end TDCSG.Physics.HingeSpin

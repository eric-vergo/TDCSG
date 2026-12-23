/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.HingeSpin
import Mathlib.Tactic.FinCases

open Complex Equiv Metric TDCSG TDCSG.Family TDCSG.Physics.HingeSpin
open TDCSG.Physics.SpinMask (center eval gate gate_fst test Word)
open scoped Real

example : register43.site 0 = 0 := rfl

example : (eval 4 3 2 [(true, 1)]).1 0 = site43 4 := by
  rw [← show register43.site 0 = 0 from rfl, register43.step_zpow]
  rfl

example : (eval 4 3 2 [(true, 2)]).1 0 = site43 5 := by
  rw [← show register43.site 0 = 0 from rfl, register43.step_zpow]
  rfl

private theorem left43 (i : Fin 6) : register43.active false i ↔ i.val < 4 := by
  change dist (site43 i) (center false) < 2 ↔ i.val < 4
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq_eq_re_im]
  fin_cases i <;> norm_num [site43, center, leftCenter] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem right43 (i : Fin 6) : register43.active true i ↔ i = 0 ∨ 4 ≤ i.val := by
  change dist (site43 i) (center true) < 2 ↔ i = 0 ∨ 4 ≤ i.val
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq_eq_re_im]
  fin_cases i <;> norm_num [site43, center, rightCenter] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

example : register43.active true 4 ∧ register43.active true 5 := by
  rw [right43, right43]
  decide

example : (∏ i, scalarPhase register43 false i) = (-1 : ℂ) ∧
    (∏ i, scalarPhase register43 true i) = (-1 : ℂ) :=
  ⟨phase_product register43 false, phase_product register43 true⟩

example : Perm.sign (turn43 false) = -1 ∧ Perm.sign (turn43 true) = 1 := by
  change Perm.sign (register43.turn false) = -1 ∧ Perm.sign (register43.turn true) = 1
  rw [turn_sign, turn_sign]
  decide

example : ∀ S : Finset (Fin 6), ∃ w, Realizes register43 w S :=
  fun S ↦ (classification register43 S).mpr (Or.inr (Or.inl (by decide)))

example : Realizes register43
    [(true, 3), (false, 4), (true, -1), (false, 4), (true, 1)] {4} :=
  parked_singleton43

-- Reversing the list in multiplication order instead singles out label five.
example : Realizes register43
    [(true, 1), (false, 4), (true, -1), (false, 4), (true, 3)] {5} := by
  have hp := signs_test register43 false [(true, -1)] (turn43 true ^ (-1 : ℤ))
    (register43.step_zpow true (-1))
  have hleft := signs_full register43 false
  have hright := signs_full register43 true
  change Signs register43
    ((test false 4 [(true, -1)] ++ [(false, 4)]) ++ [(true, 3)])
    (fun i ↦ i ∈ ({5} : Finset (Fin 6)))
  refine ((hp.xor hleft).xor hright).congr (fun i ↦ ?_)
  rw [left43, left43, right43, zpow_neg_one]
  revert i
  decide

private def site22 : Fin 3 → ℂ := ![0, -2, 2]

private def turn22 (b : Bool) : Perm (Fin 3) :=
  if b then Equiv.swap 0 2 else Equiv.swap 0 1

private def active22 (b : Bool) (i : Fin 3) : Bool :=
  if b then i != 1 else i != 2

private theorem dist22 (b : Bool) (i : Fin 3) :
    dist (site22 i) (center b) ^ 2 = if active22 b i then 1 else 9 := by
  cases b <;> fin_cases i <;> rw [dist_sq_eq_re_im] <;>
    norm_num [site22, center, leftCenter, rightCenter, active22]

private theorem strict22 (b : Bool) (i : Fin 3) :
    dist (site22 i) (center b) < 2 ↔ active22 b i := by
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist22]
  cases b <;> fin_cases i <;> norm_num [active22]

private theorem step22 (b : Bool) (i : Fin 3) :
    (gate 2 2 2 b).1 (site22 i) = site22 (turn22 b i) := by
  have hfactor : exp (-(2 * π * I / (2 : ℂ))) = -1 := by
    rw [show -(2 * (π : ℂ) * I / 2) = -(π * I) by ring]
    exact exp_neg_pi_mul_I
  have hclosed : site22 i ∈ closedBall (center b) 2 ↔ active22 b i := by
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist22]
    cases b <;> fin_cases i <;> norm_num [active22]
  rw [gate_fst (by norm_num : (0 : ℝ) ≤ 2), diskPerm_apply, diskRotation, hclosed]
  cases b <;> fin_cases i <;>
    norm_num [active22, turn22, site22, Equiv.swap_apply_def, rotation,
      center, leftCenter, rightCenter] <;> rw [hfactor] <;> norm_num

private noncomputable def register22 : Register (Fin 3) 2 2 2 where
  site := site22
  injective := by
    intro i j h
    have hr := congrArg Complex.re h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [site22] at hr
  radius_pos := by norm_num
  joint := 0
  turn := turn22
  step := step22
  clear b i h := by
    have hs := dist22 b i
    rw [h] at hs
    cases b <;> fin_cases i <;> norm_num [active22] at hs
  cover i := by
    simp only [strict22]
    fin_cases i <;> decide
  overlap i := by
    simp only [strict22]
    fin_cases i <;> decide
  reachable b i h := by
    have hg : ∀ b i, active22 b i → ∃ k : Fin 2, (turn22 b ^ k.val) (0 : Fin 3) = i := by
      decide
    obtain ⟨k, hk⟩ := hg b i ((strict22 b i).mp h)
    exact ⟨k.val, hk⟩
  card_active b := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ strict22 b i),
      Nat.card_eq_fintype_card]
    cases b <;> decide

example : ¬ ∃ w, Realizes register22 w {2} := by
  rw [classification register22 {2}]
  decide

example : ∃ w, Realizes register22 w {1, 2} := by
  rw [classification register22 {1, 2}]
  decide

#print axioms classification
#print axioms parked_singleton43

def main : IO Unit :=
  IO.println "Checked both parked images, generator phases, the explicit singleton word, and an even-order control."

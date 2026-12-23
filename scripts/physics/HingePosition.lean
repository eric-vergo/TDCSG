/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.HingePosition
import Mathlib.Tactic.FinCases

open Complex Equiv Metric TDCSG TDCSG.Family TDCSG.Physics.HingeSpin
open TDCSG.Physics.SpinMask (center eval eval_append gate gate_fst Word)
open scoped Real

private def mixed43 : Word := [(false, 1), (true, 1), (false, -1), (true, -1)]

example (i : Fin 6) : (eval 4 3 2 mixed43).1 (register43.site i) =
    register43.site ((swap 0 4 * swap 0 1 : Perm (Fin 6)) i) := by
  change (eval 4 3 2
    ([(false, 1)] ++ ([(true, 1)] ++ ([(false, -1)] ++ [(true, -1)])))).1
      (register43.site i) = _
  simp only [eval_append, Prod.fst_mul, Perm.mul_apply, register43.step_zpow, zpow_one,
    zpow_neg_one]
  suffices h : ∀ j : Fin 6, turn43 false (turn43 true
      ((turn43 false)⁻¹ ((turn43 true)⁻¹ j))) = swap 0 4 (swap 0 1 j) by
    exact congrArg register43.site (h i)
  decide

example (p : Perm (Fin 6)) :
    ∃ w : Word, ∀ i, (eval 4 3 2 w).1 (register43.site i) = register43.site (p i) :=
  (register43.exists_word_iff (by decide) (by decide) p).mpr (Or.inl (by decide))

example (i : Fin 6) (v : SpinFiber) :
    (eval 4 3 2 (mixed43 ++ parkedWord43)).2 (register43.site i, v) =
      (eval 4 3 2 mixed43).2 (register43.site i, if i = 4 then -v else v) := by
  rw [eval_append, Prod.snd_mul, Perm.mul_apply, parked_singleton43.2]
  by_cases hi : i = 4 <;> simp [hi]

private noncomputable def site33 : Fin 5 → ℂ :=
  ![0, ⟨-3 / 2, -√3 / 2⟩, ⟨-3 / 2, √3 / 2⟩,
    ⟨3 / 2, √3 / 2⟩, ⟨3 / 2, -√3 / 2⟩]

private def turn33 (b : Bool) : Perm (Fin 5) :=
  if b then
    ⟨![3, 1, 2, 4, 0], ![4, 1, 2, 0, 3], by decide, by decide⟩
  else
    ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩

private def active33 (b : Bool) (i : Fin 5) : Bool :=
  if b then i == 0 || 3 ≤ i.val else i.val < 3

private theorem dist33 (b : Bool) (i : Fin 5) :
    dist (site33 i) (center b) ^ 2 = if active33 b i then 1 else 7 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  cases b <;> fin_cases i <;> rw [dist_sq_eq_re_im] <;>
    norm_num [site33, active33, center, leftCenter, rightCenter] <;> nlinarith only [hs]

private theorem strict33 (b : Bool) (i : Fin 5) :
    dist (site33 i) (center b) < 2 ↔ active33 b i := by
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist33]
  cases b <;> fin_cases i <;> norm_num [active33]

private theorem factor33 :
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

private theorem step33 (b : Bool) (i : Fin 5) :
    (gate 3 3 2 b).1 (site33 i) = site33 (turn33 b i) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hclosed : site33 i ∈ closedBall (center b) 2 ↔ active33 b i := by
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist33]
    cases b <;> fin_cases i <;> norm_num [active33]
  rw [gate_fst (by norm_num : (0 : ℝ) ≤ 2), diskPerm_apply, diskRotation, hclosed]
  cases b <;> fin_cases i <;> simp only [turn33, Bool.false_eq_true, ite_false, ite_true] <;>
    norm_num [active33] <;> rw [rotation, factor33] <;>
    apply Complex.ext <;> norm_num [site33, center, leftCenter, rightCenter, mul_re, mul_im] <;>
    nlinarith only [hs]

private noncomputable def register33 : Register (Fin 5) 3 3 2 where
  site := site33
  injective := by
    intro i j h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    have ht : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (norm_num [site33] at hre; done)
      | norm_num [site33] at him
    all_goals linarith only [him, ht]
  radius_pos := by norm_num
  joint := 0
  turn := turn33
  step := step33
  clear b i h := by
    have hd := dist33 b i
    rw [h] at hd
    cases b <;> fin_cases i <;> norm_num [active33] at hd
  cover i := by
    simp only [strict33]
    fin_cases i <;> decide
  overlap i := by
    simp only [strict33]
    fin_cases i <;> decide
  reachable b i h := by
    have hg : ∀ b i, active33 b i → ∃ k : Fin 3, (turn33 b ^ k.val) (0 : Fin 5) = i := by
      decide
    obtain ⟨k, hk⟩ := hg b i ((strict33 b i).mp h)
    exact ⟨k.val, hk⟩
  card_active b := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ strict33 b i), Nat.card_eq_fintype_card]
    cases b <;> decide

example : (swap 1 3 : Perm (Fin 5)) ∉ register33.positionGroup := by
  rw [register33.positionGroup_classification (by decide) (by decide), Perm.sign_swap (by decide)]
  decide

example : (swap 1 2 * swap 2 4 : Perm (Fin 5)) ∈ register33.positionGroup :=
  register33.alternatingGroup_le_positionGroup (by decide) (by decide)
    (Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 2, by decide, rfl⟩ ⟨2, 4, by decide, rfl⟩)

example : ∃ u : Word, ∀ (i : Fin 5) (v : SpinFiber),
    (eval 3 3 2 u).2 (register33.site i, v) =
      (eval 3 3 2 [(true, 1)]).2
        (register33.site i, if i ∈ ({3} : Finset (Fin 5)) then -v else v) :=
  (relative_masks register33 [(true, 1)] {3}).mpr (Or.inl (by decide))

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

example : ¬ ∃ u : Word, ∀ (i : Fin 3) (v : SpinFiber),
    (eval 2 2 2 u).2 (register22.site i, v) =
      (eval 2 2 2 [(false, 1)]).2
        (register22.site i, if i ∈ ({2} : Finset (Fin 3)) then -v else v) := by
  rw [relative_masks]
  decide

example : ∃ u : Word, ∀ (i : Fin 3) (v : SpinFiber),
    (eval 2 2 2 u).2 (register22.site i, v) =
      (eval 2 2 2 [(false, 1)]).2
        (register22.site i, if i ∈ ({1, 2} : Finset (Fin 3)) then -v else v) :=
  (relative_masks register22 [(false, 1)] {1, 2}).mpr (Or.inr (Or.inr (by decide)))

#print axioms Register.mixed_cycle_mem_positionGroup
#print axioms Register.joint_cycle_mem_positionGroup
#print axioms Register.exists_word_iff
#print axioms relative_masks

def main : IO Unit :=
  IO.println "Checked a commutator and relative masks at orders (4,3), (3,3), and (2,2)."

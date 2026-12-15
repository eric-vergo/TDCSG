/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingePositionBasic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import TDCSG.Physics.HingeSpinParity

/-! # Classification of the positional group on a hinge register -/

@[expose] public section

open Equiv

namespace TDCSG.Physics.HingeSpin.Register

open SpinMask

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} {R : ℝ}
variable (P : Register ι N M R)

private theorem swap_chain_mem_positionGroup (hN : 2 ≤ N) (hM : 2 ≤ M)
    {x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) :
    swap x y * swap y z ∈ P.positionGroup := by
  let j := P.joint
  have hswap {a b : ι} (hbj : b ≠ j) (hba : b ≠ a) :
      swap a b = swap j a * swap j b * swap j a := by
    simpa only [swap_apply_left, swap_apply_of_ne_of_ne hbj hba, swap_inv]
      using swap_apply_apply (swap j a) j b
  by_cases hyj : y = j
  · subst y
    rw [swap_comm x j]
    exact P.joint_cycle_mem_positionGroup hN hM hyz.symm hxy
  by_cases hxj : x = j
  · subst x
    by_cases hzj : z = j
    · subst z
      simp [swap_comm y j, P.positionGroup.one_mem]
    rw [hswap hzj hyz.symm, mul_assoc (swap j y) (swap j z), swap_mul_self_mul]
    exact P.joint_cycle_mem_positionGroup hN hM hyj hzj
  by_cases hzj : z = j
  · subst z
    rw [swap_comm x y, hswap hxj hxy, swap_comm y j, mul_swap_mul_self]
    exact P.joint_cycle_mem_positionGroup hN hM hxj hyj
  rw [hswap hyj hxy.symm, hswap hzj hyz.symm]
  simpa only [mul_assoc] using P.positionGroup.mul_mem
    (P.positionGroup.mul_mem (P.joint_cycle_mem_positionGroup hN hM hyj hxj)
      (P.joint_cycle_mem_positionGroup hN hM hyj hxj))
    (P.joint_cycle_mem_positionGroup hN hM hyj hzj)

/-- Every even permutation is induced by an actual word on the register. -/
theorem alternatingGroup_le_positionGroup (hN : 2 ≤ N) (hM : 2 ≤ M) :
    alternatingGroup ι ≤ P.positionGroup := by
  rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  change g.IsThreeCycle at hg
  obtain ⟨x, hx⟩ : g.support.Nonempty := Finset.card_pos.mp (by rw [hg.card_support]; decide)
  have hne : x ≠ g x := (Perm.mem_support.mp hx).symm
  rw [hg.eq_swap_mul_swap_iff_mem_support.mpr hx]
  exact P.swap_chain_mem_positionGroup hN hM hne (fun h ↦ hne (g.injective h))

private theorem turn_sign_of_even (b : Bool) (hb : Even (order N M b)) :
    Perm.sign (P.turn b) = -1 := by
  rw [turn_sign, pow_succ, hb.neg_one_pow, one_mul]

private theorem turn_sign_of_odd (b : Bool) (hb : Odd (order N M b)) :
    Perm.sign (P.turn b) = 1 := by
  rw [turn_sign, pow_succ, hb.neg_one_pow]
  simp

private theorem positionGroup_le_alternatingGroup (hN : Odd N) (hM : Odd M) :
    P.positionGroup ≤ alternatingGroup ι := by
  rw [P.positionGroup_eq_closure, Subgroup.closure_le]
  rintro _ ⟨b, rfl⟩
  exact Perm.mem_alternatingGroup.mpr (P.turn_sign_of_odd b (by cases b <;> assumption))

omit [DecidableEq ι] in
private theorem mem_positionGroup_of_even_order (hN : 2 ≤ N) (hM : 2 ≤ M)
    (b : Bool) (hb : Even (order N M b)) (p : Perm ι) : p ∈ P.positionGroup := by
  classical
  rcases Int.units_eq_one_or (Perm.sign p) with hp | hp
  · exact P.alternatingGroup_le_positionGroup hN hM (Perm.mem_alternatingGroup.mpr hp)
  have h : (P.turn b)⁻¹ * p ∈ alternatingGroup ι := by
    rw [Perm.mem_alternatingGroup, map_mul, map_inv, P.turn_sign_of_even b hb, hp]
    norm_num
  simpa using P.positionGroup.mul_mem (P.turn_mem_positionGroup b)
    (P.alternatingGroup_le_positionGroup hN hM h)

/-- A positional permutation is obtainable exactly when it is even or some disk order is even. -/
theorem positionGroup_classification (hN : 2 ≤ N) (hM : 2 ≤ M) (p : Perm ι) :
    p ∈ P.positionGroup ↔ Even N ∨ Even M ∨ Perm.sign p = 1 := by
  constructor
  · intro hp
    rcases Nat.even_or_odd N with hn | hn
    · exact Or.inl hn
    rcases Nat.even_or_odd M with hm | hm
    · exact Or.inr (Or.inl hm)
    have hsign := Perm.mem_alternatingGroup.mp (P.positionGroup_le_alternatingGroup hn hm hp)
    exact Or.inr (Or.inr hsign)
  · rintro (hn | hm | hp)
    · exact P.mem_positionGroup_of_even_order hN hM false hn p
    · exact P.mem_positionGroup_of_even_order hN hM true hm p
    · exact P.alternatingGroup_le_positionGroup hN hM (Perm.mem_alternatingGroup.mpr hp)

/-- Classification phrased in terms of the plane component of the actual word evaluation. -/
theorem exists_word_iff (hN : 2 ≤ N) (hM : 2 ≤ M) (p : Perm ι) :
    (∃ w : Word, ∀ i, (eval N M R w).1 (P.site i) = P.site (p i)) ↔
      Even N ∨ Even M ∨ Perm.sign p = 1 :=
  P.mem_positionGroup.symm.trans (P.positionGroup_classification hN hM p)

end TDCSG.Physics.HingeSpin.Register
end

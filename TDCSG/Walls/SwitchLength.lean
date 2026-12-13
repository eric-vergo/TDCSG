/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenStep

/-!
# The switch length of a golden root

In cyclic order starting at i, the coordinates of the k-th root are
(−1)^k times (F_{k+1}, −F_{k+1}, F_k, 0, −F_k).
In particular, the sum of absolute values is exactly 2 F_{k+2}.
-/

@[expose] public section

namespace TDCSG.Five.Label

/-- The number of unit coordinate changes required to reach a label from zero. -/
def switchLength (a : Label) : ℕ := ∑ j, (a j).natAbs

@[simp] theorem switchLength_zero : switchLength 0 = 0 := by simp [switchLength]

@[simp] theorem switchLength_neg (a : Label) : switchLength (-a) = switchLength a := by
  simp [switchLength]

@[simp] theorem switchLength_basis (i : Fin 5) : switchLength (basis i) = 1 := by
  simp [switchLength, basis_apply, apply_ite Int.natAbs]

theorem switchLength_add_le (a b : Label) :
    switchLength (a + b) ≤ switchLength a + switchLength b := by
  unfold switchLength
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le _ _

/-- The two Fibonacci numbers occupy disjoint pairs of coordinates. -/
theorem goldenRoot_coords (k : ℕ) (i : Fin 5) (j : Fin 5) :
    goldenRoot k i (i + j) = (-1 : ℤ) ^ k *
      ![(Nat.fib (k + 1) : ℤ), -(Nat.fib (k + 1) : ℤ), Nat.fib k, 0, -(Nat.fib k : ℤ)] j := by
  induction k generalizing j with
  | zero =>
    simp only [goldenRoot, Function.iterate_zero_apply, Pi.sub_apply, basis_apply,
      add_right_inj, add_eq_left]
    fin_cases j <;> norm_num
  | succ k ih =>
    rw [goldenRoot_succ, goldenStep_apply, add_assoc, add_assoc, ih, ih, pow_succ,
      Nat.fib_add_two, Nat.cast_add]
    fin_cases j <;> norm_num <;> ring

theorem switchLength_goldenRoot (k : ℕ) (i : Fin 5) :
    switchLength (goldenRoot k i) = 2 * Nat.fib (k + 2) := by
  unfold switchLength
  rw [← Fintype.sum_equiv (Equiv.addLeft i) (fun j ↦ (goldenRoot k i (i + j)).natAbs)
      _ (fun _ ↦ rfl), Fin.sum_univ_five]
  simp only [goldenRoot_coords]
  simp [Int.natAbs_mul, Int.natAbs_pow, Nat.fib_add_two]
  omega

end TDCSG.Five.Label

end

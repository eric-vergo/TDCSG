/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReturnResolventGreen
public import TDCSG.Physics.DyadicReturn
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The rational resolvent of marked even returns

For a cut after the first `a` of `n + 1` winding bins, the normalized
weighted diagonal of the finite inverse is a quotient of two binomials.
-/

@[expose] public section

open Matrix Finset TDCSG.Physics.RadialScan TDCSG.Physics.DyadicReturn
open scoped Matrix

namespace TDCSG.Continuation.ReturnResolvent

noncomputable section

variable {K : Type*} [Field K] {n a : ℕ} {w : K}

/-- The generating parameter for a pair of half-steps. -/
def parameter (w : K) : K := -((w - 1) / (w + 1)) ^ 2

/-- One plus four times the weighted diagonal of the even resolvent. -/
def reading (n a : ℕ) (w : K) : K :=
  1 + 4 * ∑ i, (cutWeight n a i : K) *
    (1 - parameter w • edge K n ^ 2 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)⁻¹ i i

/-- The cut as a rational function of the squared Cayley variable. -/
def kernel (m a : ℕ) (v : K) : K := (v ^ a + v ^ (m - a)) / (1 + v ^ m)

private theorem factor (hp : w + 1 ≠ 0) :
    (1 - parameter w • edge K n ^ 2) * scaledInverse K n =
      (4 / (w + 1) ^ 2) • (w • scaledInverse K n +
        (w - 1) ^ 2 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) := by
  have h : edge K n ^ 2 * scaledInverse K n = (4 : K) • 1 - scaledInverse K n := by
    simpa only [shiftSquare, Matrix.add_mul, Matrix.one_mul, eq_sub_iff_add_eq] using
      (shiftSquare_mul_scaledInverse (R := K) (n := n))
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h, parameter]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  field_simp
  ring

private theorem inverse_eq [CharZero K] (hp : w + 1 ≠ 0) (hw : 1 - w ^ 2 ≠ 0)
    (hd : 1 + (w ^ 2) ^ (n + 1) ≠ 0) :
    (1 - parameter w • edge K n ^ 2 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)⁻¹ =
      ((w + 1) ^ 2 / (4 * ((1 - w ^ 2) * (1 + (w ^ 2) ^ (n + 1))))) •
      (scaledInverse K n * green w n) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, factor hp, Matrix.smul_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, green_identity, smul_smul, smul_smul]
  convert one_smul K (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) using 2
  field_simp

private theorem cut_sum (ha : a ≤ n + 1) (f : ℕ → K) :
    ∑ i : Fin (n + 1), cutWeight n a i * (f (i.val + 1) - f i.val) =
      f a - f 0 - ((a : K) / (n + 1 : ℕ)) * (f (n + 1) - f 0) := by
  have hf : (range (n + 1)).filter (· < a) = range a := by
    ext i
    simp
    omega
  simp only [cutWeight, sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_sub_distrib, ← mul_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ if i < a then f (i + 1) - f i else 0),
    Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i), ← sum_filter, hf,
    sum_range_sub, sum_range_sub]

private theorem sum_diag [CharZero K] (ha : a ≤ n + 1) (w : K) :
    (w ^ 2 - 1) * (∑ i, cutWeight n a i * green w n i i) =
      w * ((w ^ 2) ^ a + (w ^ 2) ^ (n + 1 - a) - (1 + (w ^ 2) ^ (n + 1))) := by
  let f (k : ℕ) := (w ^ 2) ^ k + (w ^ 2) ^ (n + 1 - k)
  have h (i : Fin (n + 1)) :
      (w ^ 2 - 1) * green w n i i =
        (w ^ 2 - 1) * (1 - (w ^ 2) ^ (n + 1)) + w * (f (i.val + 1) - f i.val) := by
    have hi := i.isLt
    rw [green_diag]
    unfold f
    rw [show n + 1 - (i.val + 1) = n - i.val by omega,
      show n + 1 - i.val = n - i.val + 1 by omega, pow_succ _ i.val, pow_succ _ (n - i.val)]
    ring
  simp_rw [mul_sum, mul_left_comm (w ^ 2 - 1) (cutWeight n a _), h, mul_add,
    mul_left_comm (cutWeight n a _) w]
  rw [sum_add_distrib, ← sum_mul, sum_cutWeight ha, zero_mul, zero_add, ← mul_sum, cut_sum ha]
  simp [f, add_comm]

private theorem reading_zero [CharZero K] (ha : a ≤ n + 1) :
    reading n a (0 : K) = kernel (n + 1) a ((0 : K) ^ 2) := by
  have hq : (1 - parameter (0 : K) • edge K n ^ 2 :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K)⁻¹ = (4 : K)⁻¹ • scaledInverse K n := by
    apply Matrix.inv_eq_right_inv
    have he : 1 - parameter (0 : K) • edge K n ^ 2 = shiftSquare K n := by
      simp [parameter, shiftSquare, add_comm]
    rw [he, Matrix.mul_smul, shiftSquare_mul_scaledInverse, inv_smul_smul₀ (by norm_num)]
  have hdiag (i : Fin (n + 1)) : scaledInverse K n i i =
      2 - (if i = 0 then 1 else 0) + (if i = Fin.last n then 1 else 0) := by
    simp [scaledInverse, upperShift, show i = Fin.last n ↔ i.val = n by simp only
      [Fin.ext_iff, Fin.val_last]]
  rw [reading, hq, kernel]
  simp only [Matrix.smul_apply, smul_eq_mul, hdiag, mul_left_comm (cutWeight n a _) (4 : K)⁻¹,
    ← mul_sum, mul_inv_cancel_left₀ (by norm_num : (4 : K) ≠ 0)]
  simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, sum_cutWeight ha, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rcases eq_or_ne a 0 with h | h
  · simp [h, cutWeight]
  rcases eq_or_lt_of_le ha with h' | h'
  · simp [h', cutWeight]
  · simp [cutWeight, Nat.pos_of_ne_zero h, show ¬n < a by omega, h,
      Nat.sub_ne_zero_of_lt h']
    ring

/-- The finite weighted resolvent identity, including either endpoint cut.
The change of variable sends `w = 1` to the origin of the return series. -/
theorem reading_eq [CharZero K] (ha : a ≤ n + 1) (hp : w + 1 ≠ 0)
    (hd : 1 + (w ^ 2) ^ (n + 1) ≠ 0) :
    reading n a w = kernel (n + 1) a (w ^ 2) := by
  by_cases hz : w = 0
  · subst w
    exact reading_zero ha
  by_cases hw : w = 1
  · subst w
    simp [reading, parameter, kernel, sum_cutWeight ha]
  have hq : 1 - w ^ 2 ≠ 0 := by
    rw [show 1 - w ^ 2 = -(w - 1) * (w + 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw)) hp
  have hg (i : Fin (n + 1)) :
      (scaledInverse K n * green w n) i i =
        ((1 - w ^ 2) * (1 + (w ^ 2) ^ (n + 1)) - (w - 1) ^ 2 * green w n i i) / w := by
    have h := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) K ↦ M i i)
      (green_identity w n)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h
    rw [eq_div_iff hz, mul_comm, eq_sub_iff_add_eq]
    exact h
  rw [reading, inverse_eq hp hq hd]
  simp only [Matrix.smul_apply, smul_eq_mul, hg, ← mul_div_assoc, mul_left_comm (cutWeight n a _)]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum]
  simp only [mul_sub (cutWeight n a _), mul_left_comm (cutWeight n a _) ((w - 1) ^ 2)]
  rw [sum_sub_distrib, ← sum_mul, sum_cutWeight ha, zero_mul, ← mul_sum, kernel]
  field_simp
  linear_combination -(w ^ 2 - 1) * sum_diag ha w

end

end TDCSG.Continuation.ReturnResolvent

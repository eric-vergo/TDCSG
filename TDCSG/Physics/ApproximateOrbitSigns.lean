/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Finite sign moments for simultaneous recovery

A centered quadratic form in independent signs has only two possible
pairings per off-diagonal term. We use unnormalized sums over the cube.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.ApproximateOrbit

variable {I : Type*} [DecidableEq I]

/-- A single coordinate of the uniform sign array. -/
def sign (r : I → Bool) (i : I) : ℝ := if r i then 1 else -1

/-- The centered product of two signs. -/
def pair (r : I → Bool) (i j : I) : ℝ := sign r i * sign r j - if i = j then 1 else 0

omit [DecidableEq I] in
private theorem sign_sq (r : I → Bool) (i : I) : sign r i * sign r i = 1 := by
  unfold sign
  split <;> norm_num

private def flip (i : I) : Equiv.Perm (I → Bool) where
  toFun r k := if i = k then !(r k) else r k
  invFun r k := if i = k then !(r k) else r k
  left_inv r := by funext k; by_cases h : i = k <;> simp [h]
  right_inv r := by funext k; by_cases h : i = k <;> simp [h]

private theorem sign_flip (r : I → Bool) (i j : I) :
    sign (flip i r) j = if i = j then -sign r j else sign r j := by
  by_cases h : i = j <;> cases hj : r j <;> simp [sign, flip, h, hj]

private theorem pair_comm (r : I → Bool) (i j : I) : pair r i j = pair r j i := by
  simp only [pair, mul_comm (sign r i), eq_comm (a := i)]

private theorem pair_self (r : I → Bool) (i : I) : pair r i i = 0 := by
  simp [pair, sign_sq]

variable [Fintype I]

private theorem unpaired (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    ∑ r : I → Bool, sign r i * sign r j * (sign r k * sign r l) = 0 := by
  have h := Equiv.sum_comp (flip i) (fun r ↦ sign r i * sign r j * (sign r k * sign r l))
  simp only [sign_flip, ite_true, ite_eq_right hij, ite_eq_right hik, ite_eq_right hil, neg_mul,
    Finset.sum_neg_distrib] at h
  linarith

private theorem pair_sq (i j : I) (hij : i ≠ j) :
    ∑ r : I → Bool, pair r i j * pair r i j = (Fintype.card (I → Bool) : ℝ) := by
  have h (r) : pair r i j * pair r i j = 1 := by
    simp only [pair, ite_eq_right hij, sub_zero]
    rw [mul_mul_mul_comm, sign_sq, sign_sq, one_mul]
  simp [h]

/-- Only the two orderings of an off-diagonal pair contribute. -/
theorem pairMoment (i j k l : I) (hij : i ≠ j) :
    ∑ r : I → Bool, pair r i j * pair r k l =
      (if i = k ∧ j = l then (Fintype.card (I → Bool) : ℝ) else 0) +
      (if j = k ∧ i = l then (Fintype.card (I → Bool) : ℝ) else 0) := by
  by_cases hkl : k = l
  · subst l
    have h : ¬ (i = k ∧ j = k) := fun h ↦ hij (h.1.trans h.2.symm)
    simp [pair_self, h, and_comm (a := j = k)]
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simp [pair_sq _ _ hij, hij]
    · simp only [pair, ite_eq_right hij, ite_eq_right hkl, sub_zero,
        hij.symm, hjl, and_false, false_and, ite_false, add_zero]
      simpa only [mul_comm (sign _ j) (sign _ i)] using unpaired j i i l hij.symm hij.symm hjl
  by_cases hil : i = l
  · subst l
    by_cases hjk : j = k
    · subst k
      simp only [pair_comm _ j i, pair_sq _ _ hij, hij, false_and, ite_false, zero_add,
        and_self, ite_true]
    · simp only [pair, ite_eq_right hij, ite_eq_right hkl, sub_zero, hik, hjk, false_and,
        ite_false, add_zero]
      simpa only [mul_comm (sign _ j) (sign _ i)] using unpaired j i k i hij.symm hjk hij.symm
  simpa only [pair, ite_eq_right hij, ite_eq_right hkl, sub_zero, hik, hil, false_and, and_false,
    ite_false, add_zero] using unpaired i j k l hij hik hil

/-- The centered quadratic form, with its diagonal removed. -/
def centered (a : I → I → ℝ) (r : I → Bool) : ℝ :=
  ∑ i, ∑ j, pair r i j * a i j

private theorem extract (a : I → I → ℝ) (i j : I) (hij : i ≠ j) :
    ∑ r : I → Bool, pair r i j * centered a r =
      (Fintype.card (I → Bool) : ℝ) * (a i j + a j i) := by
  simp only [centered, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
    arg 2; ext l
    rw [← Finset.sum_mul, pairMoment i j k l hij]
  simp [add_mul, Finset.sum_add_distrib, ite_mul, ite_and, mul_add]

/-- A sign average controls the sum of squared entries, including the
case of a nonsymmetric coefficient array. -/
theorem signMoment (a : I → I → ℝ) :
    ∑ r : I → Bool, centered a r ^ 2 ≤
      (Fintype.card (I → Bool) : ℝ) * (2 * ∑ i, ∑ j, (a i j) ^ 2) := by
  let N := (Fintype.card (I → Bool) : ℝ)
  have h (i j : I) :
      ∑ r : I → Bool, pair r i j * a i j * centered a r ≤
        N * (a i j ^ 2 + (a i j ^ 2 + a j i ^ 2) / 2) := by
    by_cases hij : i = j
    · subst j
      simp only [pair_self, zero_mul, Finset.sum_const_zero]
      dsimp [N]
      positivity
    simp_rw [mul_right_comm _ (a i j), ← Finset.sum_mul, extract a i j hij, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (a i j - a j i)]
  calc
    _ = ∑ i, ∑ j, ∑ r : I → Bool, pair r i j * a i j * centered a r := by
      simp_rw [sq]
      conv_lhs =>
        arg 2; ext r; lhs; unfold centered
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ i, ∑ j, N * (a i j ^ 2 + (a i j ^ 2 + a j i ^ 2) / 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, N]
      rw [show (∑ i, ∑ j, a j i ^ 2) = ∑ i, ∑ j, a i j ^ 2 from Finset.sum_comm]
      ring

/-- Complex entries use the same signs on the two Cartesian components. -/
theorem complexSignMoment (a : I → I → ℂ) :
    ∑ r : I → Bool, ‖∑ i, ∑ j, (pair r i j : ℂ) * a i j‖ ^ 2 ≤
      (Fintype.card (I → Bool) : ℝ) * (2 * ∑ i, ∑ j, ‖a i j‖ ^ 2) := by
  have h := add_le_add (signMoment fun i j ↦ (a i j).re)
    (signMoment fun i j ↦ (a i j).im)
  simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Finset.sum_add_distrib, centered,
    mul_add] using h

end TDCSG.Physics.ApproximateOrbit

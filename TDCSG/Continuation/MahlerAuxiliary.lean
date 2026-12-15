/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerBasic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Sharp order of cancellation by an auxiliary polynomial
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Polynomial

private theorem exists_kernel {L n : ℕ} (h : L < n ^ 2)
    (F : (Fin n → Fin n → ℚ) →ₗ[ℚ] (Fin L → ℚ)) :
    ∃ v, v ≠ 0 ∧ F v = 0 := by
  by_contra! hn
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv'
    exact hn v hv' hv
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hd
  apply h.not_ge
  simpa [Module.finrank_pi, sq] using hd

/-- For any substitution `Y = S(X)`, fewer than `(d+1)^2` vanishing conditions at
zero admit a nonzero solution of degree at most `d` in each variable. -/
theorem auxiliary (L d : ℕ) (S : ℚ[X]) (h : L < (d + 1) ^ 2) :
    ∃ P : (ℚ[X])[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ j, (P.coeff j).natDegree ≤ d) ∧
      X ^ L ∣ P.eval S := by
  let B : (Fin (d + 1) → Fin (d + 1) → ℚ) →ₗ[ℚ] (ℚ[X])[X] :=
    ((ofFn (R := ℚ[X]) (d + 1)).restrictScalars ℚ).comp
      ((ofFn (R := ℚ) (d + 1)).compLeft (Fin (d + 1)))
  let E := (aeval S : (ℚ[X])[X] →ₐ[ℚ[X]] ℚ[X]).toLinearMap.restrictScalars ℚ
  obtain ⟨v, hv, hF⟩ := exists_kernel h ((toFn L).comp (E.comp B))
  let w : Fin (d + 1) → ℚ[X] := fun j ↦ ofFn (d + 1) (v j)
  refine ⟨ofFn (d + 1) w, ?_, Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) w), ?_, ?_⟩
  · intro hz
    have hw : w = 0 := injective_ofFn _ (hz.trans (map_zero _).symm)
    apply hv
    funext j
    apply injective_ofFn (d + 1)
    rw [Pi.zero_apply, map_zero]
    exact congrFun hw j
  · intro j
    by_cases hj : j < d + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hj]
      exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) (v ⟨j, hj⟩))
    rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj), natDegree_zero]
    exact Nat.zero_le _
  · apply X_pow_dvd_iff.mpr
    exact fun i hi ↦ congrFun hF ⟨i, hi⟩

/-- At `Y = X^(d+1)` all coefficient positions are disjoint. -/
theorem coeff_eval_base {d i j : ℕ} {P : (ℚ[X])[X]} (hP : P.natDegree ≤ d)
    (hc : ∀ j, (P.coeff j).natDegree ≤ d) (hi : i ≤ d) (hj : j ≤ d) :
    (P.eval (X ^ (d + 1))).coeff (i + (d + 1) * j) = (P.coeff j).coeff i := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), finsetSum_coeff,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [← pow_mul, coeff_mul_X_pow]
  intro k _ hkj
  rw [← pow_mul, coeff_mul_X_pow']
  rcases lt_or_gt_of_ne hkj with hk | hk
  · have he := Nat.mul_le_mul_left (d + 1) hk
    rw [Nat.mul_succ] at he
    rw [ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt ((hc k).trans_lt (by omega))
  have he := Nat.mul_le_mul_left (d + 1) hk
  rw [Nat.mul_succ] at he
  rw [ite_eq_right (by omega)]

/-- The strict bound in `auxiliary` is sharp simultaneously for every degree. -/
theorem auxiliary_sharp {d : ℕ} {P : (ℚ[X])[X]} (hP : P.natDegree ≤ d)
    (hc : ∀ j, (P.coeff j).natDegree ≤ d) (h : X ^ ((d + 1) ^ 2) ∣ P.eval (X ^ (d + 1))) :
    P = 0 := by
  ext j i
  rw [coeff_zero, coeff_zero]
  by_cases hj : j ≤ d
  · by_cases hi : i ≤ d
    · rw [← coeff_eval_base hP hc hi hj]
      apply X_pow_dvd_iff.mp h
      have he := Nat.mul_le_mul_left (d + 1) hj
      rw [sq, Nat.mul_succ]
      omega
    exact coeff_eq_zero_of_natDegree_lt ((hc j).trans_lt (lt_of_not_ge hi))
  rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (lt_of_not_ge hj)), coeff_zero]

end TDCSG.Continuation.Mahler

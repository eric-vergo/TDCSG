/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.GateRecovery
public import TDCSG.Physics.RadialScan
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first two physical periods in a square system of gates

For `n + 1` winding bins, differencing adjacent first-period counts
yields a recurrence for the prefix sums. At period two a width-one
gate gives a weighted sum of the same prefixes.
-/

@[expose] public section

namespace TDCSG.Physics.RadialScan.SquareGate

open Finset

noncomputable section

variable {n : ℕ}

/-- Sum of the first `k` weights. -/
def prefixSum (w : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ i.val < k), w i

private lemma filter_succ (i : Fin (n + 1)) :
    univ.filter (fun j : Fin (n + 1) ↦ j.val < i.val + 1) =
      insert i (univ.filter fun j ↦ j.val < i.val) := by
  ext j
  simp only [mem_filter, mem_insert, mem_univ, true_and, Fin.ext_iff]
  omega

@[simp] theorem prefix_zero (w : Fin (n + 1) → ℝ) : prefixSum w 0 = 0 := by
  simp [prefixSum]

theorem prefix_succ (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    prefixSum w (i.val + 1) = w i + prefixSum w i.val := by
  rw [prefixSum, filter_succ, sum_insert (by simp), prefixSum]

@[simp] theorem gatedCount_zero (w : Fin (n + 1) → ℝ) (p : ℕ) :
    gatedCount 0 w p = 0 := by
  simp [gatedCount]

/-- The one-bin step in the first period, indexed by the reversed gate width. -/
theorem first_difference (w : Fin (n + 1) → ℝ) (k : ℕ) (hk : k ≤ n) :
    gatedCount (n + 1 - k) w 0 - gatedCount (n - k) w 0 =
      prefixSum w (k + 1) + 3 * prefixSum w k := by
  let j : Fin (n + 1) := ⟨n - k, by omega⟩
  rw [show n + 1 - k = j.val + 1 by dsimp [j]; omega, gatedCount, filter_succ,
    sum_insert (by simp), gatedCount, show n - k = j.val from rfl, add_sub_cancel_right]
  simp only [Nat.mul_zero, Nat.zero_add, pow_one, prefixSum, sum_filter, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i.val k with h | h | h
  · have h' : j.val + i.val < n := by dsimp [j]; omega
    simp [edge, h', show i.val + j.val < n by omega, h, Nat.lt_succ_of_lt h]
    ring
  · have h' : j.val + i.val = n := by dsimp [j]; omega
    simp [edge, show j.val + k = n by omega, show k + j.val = n by omega, h]
  · have h' : n < j.val + i.val := by dsimp [j]; omega
    simp [edge, h'.not_gt, h'.ne', h.not_gt, show ¬i.val < k + 1 by omega]

private lemma prefix_affine (r : ℕ) (hr : r ≤ n) :
    prefixSum (fun i : Fin (n + 1) ↦ 4 * ((n : ℝ) - i.val) + 2) r =
      4 * (n : ℝ) * r - 2 * (r : ℝ) ^ 2 + 4 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prefix_succ _ (⟨r, by omega⟩ : Fin (n + 1)), Nat.cast_succ]
    dsimp only
    rw [ih (by omega)]
    ring

/-- First column of the cubic return matrix. Saturation contributes the extra unit. -/
theorem edge_cube_zero (i : Fin (n + 1)) :
    (edge ℝ n ^ 3) i 0 =
      4 * ((n : ℝ) ^ 2 + 2 * n - (i.val : ℝ) ^ 2 - i.val) + if i.val = n then 1 else 0 := by
  let q (j : Fin (n + 1)) : ℝ := 4 * ((n : ℝ) - j.val) + 2
  have hprod : (edge ℝ n * shiftSquare ℝ n) i 0 = 2 * prefixSum q i.rev.val + q i.rev := by
    have h (j : Fin (n + 1)) : edge ℝ n i j * shiftSquare ℝ n j 0 =
        2 * (if j.val < i.rev.val then q j else 0) + if j = i.rev then q j else 0 := by
      rw [show edge ℝ n i j = edge ℝ n j i by simp [edge, Nat.add_comm],
        ← Fin.rev_rev i, edge_apply_rev, Fin.rev_rev, edge_sq_add_one_apply]
      simp only [Fin.val_zero, max_eq_left (Nat.zero_le _), q, Fin.lt_def]
      by_cases he : j = i.rev
      · simp [he]
      · simp [he]
    simp only [Matrix.mul_apply, h, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ,
      ite_true, prefixSum, sum_filter]
  rw [shiftSquare, Matrix.mul_add, Matrix.mul_one, ← pow_succ', Matrix.add_apply] at hprod
  have hi := Nat.le_of_lt_succ i.isLt
  have hrev : i.rev.val = n - i.val := by simp [Fin.val_rev]
  refine (eq_sub_of_add_eq hprod).trans ?_
  unfold q
  rw [hrev, prefix_affine _ (Nat.sub_le ..), Nat.cast_sub hi]
  rcases hi.eq_or_lt with h | h
  · simp only [edge, Fin.val_zero, Nat.add_zero, h, lt_self_iff_false, ↓reduceIte]
    ring
  · simp only [edge, Fin.val_zero, Nat.add_zero, h, h.ne, ↓reduceIte]
    ring

private def coeff (n i : ℕ) : ℝ :=
  8 * ((n : ℝ) ^ 2 + 2 * n - (i : ℝ) ^ 2 - i)

private theorem coeff_sum (w : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, coeff n i.val * w i.castSucc =
      8 * n * prefixSum w n + ∑ i ∈ range n, 16 * ((i : ℝ) + 1) * prefixSum w (i + 1) := by
  let f (i : ℕ) := coeff n i * prefixSum w i
  have h (i : Fin n) : coeff n i.val * w i.castSucc =
      f (i.val + 1) - f i.val + 16 * ((i.val : ℝ) + 1) * prefixSum w (i.val + 1) := by
    have hi := prefix_succ w i.castSucc
    simp only [Fin.val_castSucc] at hi
    simp only [f, coeff, Nat.cast_succ, hi]
    ring
  simp_rw [h]
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i),
    Fin.sum_univ_eq_sum_range (fun i ↦ 16 * ((i : ℝ) + 1) * prefixSum w (i + 1)),
    sum_range_sub]
  simp only [f, prefix_zero, mul_zero, sub_zero, coeff]
  ring

/-- Summation by parts for the raw second-period anchor, including the closing edge. -/
theorem second_period (w : Fin (n + 1) → ℝ) (hn : 1 ≤ n) :
    gatedCount 1 w 1 = (4 * (n : ℝ) + 1) * gatedCount 1 w 0 +
      (8 * n - 4) * prefixSum w n +
      ∑ i ∈ range (n - 1), 16 * ((i : ℝ) + 1) * prefixSum w (i + 1) := by
  have hc (i : Fin n) :
      (w i.castSucc * edge ℝ n 0 i.castSucc) * (edge ℝ n ^ 3) i.castSucc 0 =
        coeff n i.val * w i.castSucc := by
    rw [edge_cube_zero]
    simp only [edge, Fin.val_zero, Nat.zero_add, Fin.val_castSucc, i.isLt, i.isLt.ne,
      ↓reduceIte, coeff]
    ring
  have hs := first_difference w n le_rfl
  have hlast := prefix_succ w (Fin.last n)
  simp only [Fin.val_last] at hlast
  rw [Nat.add_sub_cancel_left, Nat.sub_self, gatedCount_zero, sub_zero,
    hlast] at hs
  have ht : (∑ i ∈ range n, 16 * ((i : ℝ) + 1) * prefixSum w (i + 1)) =
      (∑ i ∈ range (n - 1), 16 * ((i : ℝ) + 1) * prefixSum w (i + 1)) +
        16 * n * prefixSum w n := by
    simpa only [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
      using sum_range_succ (fun i ↦ 16 * ((i : ℝ) + 1) * prefixSum w (i + 1)) (n - 1)
  rw [gatedCount_one, anchored, Fin.sum_univ_castSucc]
  change (∑ i : Fin n, (w i.castSucc * edge ℝ n 0 i.castSucc) *
    (edge ℝ n ^ 3) i.castSucc 0) + _ = _
  simp_rw [hc]
  rw [coeff_sum, ht, hs]
  norm_num only [show 2 * 1 + 1 = (3 : ℕ) by decide]
  rw [edge_cube_zero]
  simp only [Fin.val_last, edge, Fin.val_zero, Nat.zero_add, lt_self_iff_false, ↓reduceIte]
  ring

end

end TDCSG.Physics.RadialScan.SquareGate

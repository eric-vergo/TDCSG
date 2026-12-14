/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareGateRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A square gate decoder and its first-period control
-/

@[expose] public section

namespace TDCSG.Physics.RadialScan.SquareGate

open Finset

noncomputable section

variable {n : ℕ}

/-- Control system using every width at period one. -/
def firstOnly (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  readings (fun j ↦ j.val + 1) (fun _ ↦ 0)

theorem firstOnly_apply (w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    firstOnly n w j = gatedCount (j.val + 1) w 0 := rfl

private theorem forward_bound (w : Fin (n + 1) → ℝ) (ε : ℝ)
    (h : ∀ j, |firstOnly n w j| ≤ ε) (i : Fin (n + 1)) :
    |w i| ≤ (4 * 3 ^ n - 3) * ε := by
  have hε := (abs_nonneg _).trans (h 0)
  have hraw (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n + 1) : |gatedCount j w 0| ≤ ε := by
    simpa only [firstOnly_apply, Nat.sub_add_cancel hj] using h ⟨j - 1, by omega⟩
  have hs (k : ℕ) (hk : k ≤ n) : |prefixSum w k| ≤ (3 ^ k - 1) * ε := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := first_difference w k (by omega)
      have hp := abs_le.mp (hraw (n + 1 - k) (by omega) (by omega))
      have hm := abs_le.mp (hraw (n - k) (by omega) (by omega))
      have hx := abs_le.mp (ih (by omega))
      rw [pow_succ, abs_le]
      constructor <;> linarith
  have hi := Nat.le_of_lt_succ i.isLt
  have he := prefix_succ w i
  have hx := abs_le.mp (hs i.val hi)
  rw [abs_le]
  rcases hi.eq_or_lt with hi | hi
  · have hd := first_difference w n le_rfl
    have hp := abs_le.mp (hraw 1 le_rfl (by omega))
    rw [hi] at he hx
    rw [Nat.add_sub_cancel_left, Nat.sub_self, gatedCount_zero] at hd
    constructor <;> linarith
  · have hy := abs_le.mp (hs _ hi)
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hi.le) hε
    have hq := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hi) hε
    have hr := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1 : ℝ) ≤ 3 by norm_num)
      (n := n)) hε
    constructor <;> linarith

private theorem last_of_alternating (hn : 1 ≤ n) (w : Fin (n + 1) → ℝ) (b : ℝ)
    (hfull : gatedCount (n + 1) w 0 = 1)
    (hrest : ∀ k < n, gatedCount (n - k) w 0 = (-1) ^ (k + 1) * b) :
    w (Fin.last n) = (-1) ^ n * (4 * 3 ^ (n - 1) * (1 + 2 * b) - 3 * b) := by
  have hs (k : ℕ) (hk : k < n) :
      prefixSum w (k + 1) = (-1) ^ k * (3 ^ k * (1 + 2 * b) - b) := by
    induction k with
    | zero =>
      have hd := first_difference w 0 (by omega)
      rw [hrest 0 hk, Nat.sub_zero, hfull, prefix_zero] at hd
      norm_num at hd ⊢
      linarith
    | succ k ih =>
      have hd := first_difference w (k + 1) hk.le
      rw [show n + 1 - (k + 1) = n - k by omega, hrest k (by omega), hrest _ hk,
        ih (by omega)] at hd
      rw [pow_succ, pow_succ, pow_succ] at hd
      rw [pow_succ, pow_succ]
      linarith
  have hsn := hs (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at hsn
  have hd := first_difference w n le_rfl
  have he := prefix_succ w (Fin.last n)
  simp only [Fin.val_last] at he
  rw [show n + 1 - n = n - (n - 1) by omega, hrest _ (by omega),
    Nat.sub_add_cancel hn, Nat.sub_self, gatedCount_zero, he, hsn] at hd
  have hp : (-1 : ℝ) ^ n = (-1) ^ (n - 1) * (-1) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hp] at hd ⊢
  linarith

private lemma alternating_data (w : Fin (n + 1) → ℝ)
    (hw : firstOnly n w = (fun j ↦ (-1) ^ (n - j.val))) :
    gatedCount (n + 1) w 0 = 1 ∧
      ∀ k < n, gatedCount (n - k) w 0 = (-1) ^ (k + 1) * 1 := by
  constructor
  · simpa only [firstOnly_apply, Fin.val_last, Nat.sub_self, pow_zero]
      using congrFun hw (Fin.last n)
  intro k hk
  have h := congrFun hw ⟨n - k - 1, by omega⟩
  simp only [firstOnly_apply] at h
  rw [show n - k - 1 + 1 = n - k by omega, show n - (n - k - 1) = k + 1 by omega] at h
  exact h.trans (mul_one _).symm

/-- Sharp amplification for the control, with alternating raw errors. -/
theorem firstOnly_optimal (hn : 1 ≤ n) :
    Sharp (firstOnly n) (4 * 3 ^ n - 3) := by
  refine sharp_of_witness _ _ forward_bound (fun j ↦ (-1) ^ (n - j.val))
    (by intro j; simp [abs_pow]) ?_
  intro w hw
  obtain ⟨hfull, hrest⟩ := alternating_data w hw
  have hp : (3 : ℝ) ^ n = 3 ^ (n - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [last_of_alternating hn w 1 hfull hrest, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg, hp]
  · ring
  · linarith [one_le_pow₀ (show (1 : ℝ) ≤ 3 by norm_num) (n := n - 1)]

/-- Changing just the full first-period gate by one costs exponentially much
at the last bin. -/
theorem firstOnly_single (hn : 1 ≤ n) :
    ∃ w : Fin (n + 1) → ℝ, (∀ j, firstOnly n w j = if j.val = n then 1 else 0) ∧
      |w (Fin.last n)| = 4 * 3 ^ (n - 1) := by
  obtain ⟨D, hinv, _⟩ := (firstOnly_optimal hn).upper
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinv.injective
    (fun j ↦ if j.val = n then 1 else 0)
  refine ⟨w, fun j ↦ congrFun hw j, ?_⟩
  have hfull : gatedCount (n + 1) w 0 = 1 := by
    simpa only [firstOnly_apply, Fin.val_last, ↓reduceIte] using congrFun hw (Fin.last n)
  have hrest (k : ℕ) (hk : k < n) : gatedCount (n - k) w 0 = (-1) ^ (k + 1) * 0 := by
    have h := congrFun hw ⟨n - k - 1, by omega⟩
    simp only [firstOnly_apply] at h
    rw [show n - k - 1 + 1 = n - k by omega, ite_eq_right (by omega)] at h
    rw [h, mul_zero]
  rw [last_of_alternating hn w 0 hfull hrest]
  norm_num [abs_mul, abs_pow]

end

end TDCSG.Physics.RadialScan.SquareGate

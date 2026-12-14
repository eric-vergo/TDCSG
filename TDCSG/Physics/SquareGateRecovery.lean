/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareGateAnchor
public import TDCSG.Physics.SquareGateNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Backward recovery with a single second-period reading
-/

@[expose] public section

namespace TDCSG.Physics.RadialScan.SquareGate

open Finset

noncomputable section

variable {n : ℕ}

/-- Widths one through `n` at period one, followed by width one at period two. -/
def readout (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  readings (fun j ↦ if j.val < n then j.val + 1 else 1)
    (fun j ↦ if j.val < n then 0 else 1)

theorem readout_apply (w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    readout n w j =
      if j.val < n then gatedCount (j.val + 1) w 0 else gatedCount 1 w 1 := by
  simp only [readout, readings, LinearMap.coe_mk, AddHom.coe_mk]
  split <;> rfl

private theorem first_read (w : Fin (n + 1) → ℝ) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    gatedCount j w 0 = readout n w ⟨j - 1, by omega⟩ := by
  rw [readout_apply, ite_eq_left (by dsimp; omega), Nat.sub_add_cancel hj]

private theorem last_read (w : Fin (n + 1) → ℝ) :
    gatedCount 1 w 1 = readout n w (Fin.last n) := by
  rw [readout_apply, ite_eq_right (by simp)]

private theorem last_weight (w : Fin (n + 1) → ℝ) :
    w (Fin.last n) = gatedCount 1 w 0 - 4 * prefixSum w n := by
  have h := first_difference w n le_rfl
  have hs := prefix_succ w (Fin.last n)
  simp only [Fin.val_last] at hs
  rw [Nat.add_sub_cancel_left, Nat.sub_self, gatedCount_zero, hs] at h
  linarith

private theorem prefix_bound (hn : 1 ≤ n) (w : Fin (n + 1) → ℝ) (ε : ℝ)
    (h : ∀ j, |readout n w j| ≤ ε) (k : ℕ) (hk : k ≤ n) :
    |prefixSum w k| ≤ terminalLoss n * ε := by
  have hraw (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : |gatedCount j w 0| ≤ ε := by
    rw [first_read w j hj hjn]
    exact h _
  induction hk using Nat.decreasingInduction with
  | self =>
    have he := terminal w hn
    have hb := correction_bound hn (Y := fun j ↦ gatedCount j w 0) hraw
    have ha : |gatedCount 1 w 1| ≤ ε := by rw [last_read]; exact h _
    rw [terminalLoss, div_mul_eq_mul_div, le_div_iff₀ (denom_pos hn), mul_comm,
      ← abs_of_pos (denom_pos hn), ← abs_mul]
    rw [eq_sub_of_add_eq' he.symm]
    exact (abs_sub ..).trans (by linarith)
  | of_succ k hk ih =>
    have hε := (abs_nonneg _).trans (h 0)
    have hc := mul_le_mul_of_nonneg_right (one_lt_terminalLoss hn).le hε
    by_cases hzero : k = 0
    · rw [hzero, prefix_zero, abs_zero]
      linarith
    have hd := first_difference w k hk.le
    have hp := abs_le.mp (hraw (n + 1 - k) (by omega) (by omega))
    have hm := abs_le.mp (hraw (n - k) (by omega) (by omega))
    rw [abs_le] at ih ⊢
    constructor <;> linarith

private theorem profile_bound (hn : 1 ≤ n) (w : Fin (n + 1) → ℝ) (ε : ℝ)
    (h : ∀ j, |readout n w j| ≤ ε) (i : Fin (n + 1)) : |w i| ≤ loss n * ε := by
  have hb := prefix_bound hn w ε h
  have hε := (abs_nonneg _).trans (h 0)
  have hc := mul_le_mul_of_nonneg_right (one_lt_terminalLoss hn).le hε
  unfold loss
  rw [abs_le]
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with hi | hi
  · rw [show i = Fin.last n from Fin.ext hi, last_weight w, first_read w 1 le_rfl hn]
    have hx := abs_le.mp (h ⟨0, by omega⟩)
    have hy := abs_le.mp (hb n le_rfl)
    constructor <;> linarith
  · have hx := abs_le.mp (hb _ hi)
    have hy := abs_le.mp (hb _ hi.le)
    have hs := prefix_succ w i
    constructor <;> linarith

/-- Sharp amplification for every grid of at least two bins, under independent
errors in the original readings. -/
theorem optimal (hn : 1 ≤ n) : Sharp (readout n) (loss n) := by
  let y (j : Fin (n + 1)) : ℝ := if j.val < n then 1 else -1
  refine sharp_of_witness _ _ (profile_bound hn) y (by intro j; unfold y; split <;> norm_num) ?_
  intro w hw
  have hfirst (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : gatedCount j w 0 = 1 := by
    rw [first_read w j hj hjn, hw]
    exact ite_eq_left (by dsimp; omega)
  have he := terminal w hn
  rw [last_read, hw, correction_const hn (Y := fun j ↦ gatedCount j w 0) hfirst] at he
  simp only [y, Fin.val_last, lt_self_iff_false, ↓reduceIte] at he
  have hs : -prefixSum w n = terminalLoss n := by
    rw [terminalLoss, eq_div_iff (denom_pos hn).ne']
    linarith
  have hc := one_lt_terminalLoss hn
  rw [last_weight w, hfirst 1 le_rfl hn, abs_of_pos (by linarith), loss]
  linarith

end

end TDCSG.Physics.RadialScan.SquareGate

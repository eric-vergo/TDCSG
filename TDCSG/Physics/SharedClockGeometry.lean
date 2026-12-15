/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SharedClockBasic
public import TDCSG.Physics.SharedClockTable

/-!
# The six physical positions of the thick square
-/

@[expose] public noncomputable section

open Equiv Real TDCSG.Physics.SpinMask TDCSG.Physics.SensorBlocks TDCSG.Physics.ThickClock

namespace TDCSG.Physics.SharedClock

/-- A half-tick clockwise from the positive real ray. -/
def reference := Circle.exp (-(π / 4))

theorem opposite_phase : phase reference (2 : ZMod 4) = Circle.exp (3 * π / 4) := by
  rw [phase, reference, ZMod.toCircle_eq_circleExp, ← Circle.exp_add,
    show (-(2 : ZMod 4)).val = 2 by decide]
  congr 1
  push_cast
  ring

/-- At radius two the closed right disk sees precisely ticks 0 and 1. -/
theorem square_test (j : ZMod 4) : Active reference 2 j ↔ j.val < 2 := by
  have h : reference * ZMod.toCircle j = Circle.exp (-(π / 4) + 2 * π * (j.val / 4)) := by
    rw [reference, Circle.exp_add, ZMod.toCircle_eq_circleExp]
    norm_num
  rw [angle_test (by norm_num) (by norm_num) _ h, width,
    cos_arccos (by norm_num) (by norm_num)]
  have hs : 1 ≤ √2 := by norm_num [Real.one_le_sqrt]
  have ht := j.val_lt
  generalize j.val = n at *
  interval_cases n
  · norm_num [cos_pi_div_four]
    linarith
  · rw [show -(π / 4) + 2 * π * ((↑(1 : ℕ) : ℝ) / 4) = π / 4 by push_cast; ring]
    norm_num [cos_pi_div_four]
    linarith
  · rw [show -(π / 4) + 2 * π * ((↑(2 : ℕ) : ℝ) / 4) = π - π / 4 by push_cast; ring,
      cos_pi_sub, cos_pi_div_four]
    norm_num
    linarith
  · rw [show -(π / 4) + 2 * π * ((↑(3 : ℕ) : ℝ) / 4) = π + π / 4 by push_cast; ring,
      add_comm π (π / 4), cos_add_pi, cos_pi_div_four]
    norm_num
    linarith

/-- Embed the four main labels. -/
def main (i : ZMod 4) : Fin 6 := ⟨i.val, i.val_lt.trans (by decide)⟩

/-- The two last labels are the physical reflections of ticks 0 and 1. -/
def position : Fin 6 → ℂ :=
  ![site reference (0 : ZMod 4), site reference (1 : ZMod 4),
    site reference (2 : ZMod 4), site reference (3 : ZMod 4),
    bay reference (0 : ZMod 4), bay reference (1 : ZMod 4)]

theorem position_main (i : ZMod 4) : position (main i) = site reference i := by
  fin_cases i <;> rfl

private theorem labels (i : Fin 6) : (∃ a, i = main a) ∨ i = 4 ∨ i = 5 := by
  revert i
  decide +kernel

theorem position_injective : Function.Injective position := by
  have hn : position 4 ≠ position 5 :=
    fun h ↦ (by decide : (0 : ZMod 4) ≠ 1) (site_injective reference (sub_right_injective h))
  intro i j he
  rcases labels i with ⟨a, rfl⟩ | rfl | rfl <;>
    rcases labels j with ⟨b, rfl⟩ | rfl | rfl <;>
    try simp only [position_main] at he
  · exact congrArg main (site_injective reference he)
  · exact (bay_ne_site reference (0 : ZMod 4) a he.symm).elim
  · exact (bay_ne_site reference (1 : ZMod 4) a he.symm).elim
  · exact (bay_ne_site reference (0 : ZMod 4) b he).elim
  · rfl
  · exact (hn he).elim
  · exact (bay_ne_site reference (1 : ZMod 4) b he).elim
  · exact (hn he.symm).elim
  · rfl

private theorem right_step (i : Fin 6) :
    diskPerm 2 rightCenter 2 (position i) = position (step 4 i) := by
  have ha := (square_test 0).mpr (by decide)
  have hb := (square_test 1).mpr (by decide)
  fin_cases i
  · exact park ha
  · exact park hb
  · rw [← zpow_one (diskPerm 2 rightCenter 2)]
    exact idle (mt (square_test 2).mp (by decide)) 1
  · rw [← zpow_one (diskPerm 2 rightCenter 2)]
    exact idle (mt (square_test 3).mp (by decide)) 1
  · exact release ha
  · exact release hb

/-- Every signed power, including zero, agrees with the corresponding table row. -/
theorem signed_step (b : Block) (i : Fin 6) :
    (gate 4 2 2 b.1 ^ b.2).1 (position i) = position (step (reduce b) i) := by
  obtain ⟨s, k⟩ := b
  cases s <;> simp only [gate_zpow_fst (by norm_num : (0 : ℝ) ≤ 2), center,
    Bool.false_eq_true, ↓reduceIte, reduce]
  · have hm : ∀ a t : ZMod 4, step ⟨t.val, t.val_lt.trans (by decide)⟩ (main a) =
        main (a - t) := by decide +kernel
    have hb : ∀ t : ZMod 4, step ⟨t.val, t.val_lt.trans (by decide)⟩ 4 = 4 ∧
        step ⟨t.val, t.val_lt.trans (by decide)⟩ 5 = 5 := by decide +kernel
    rcases labels i with ⟨a, rfl⟩ | rfl | rfl
    · rw [hm, position_main, position_main, shift (by norm_num)]
    · rw [(hb _).1]
      exact hold (by norm_num) reference (0 : ZMod 4) k
    rw [(hb _).2]
    exact hold (by norm_num) reference (1 : ZMod 4) k
  rw [zpow_eq_zpow_emod' _ (diskPerm_pow_order (by decide : 2 ≠ 0) _ _), Nat.cast_ofNat]
  rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with h | h
  · rw [h, zpow_zero, Perm.one_apply, ite_eq_left rfl,
      show step 0 i = i by revert i; decide +kernel]
  rw [h, zpow_one, ite_eq_right (by decide), right_step]

theorem eval_position (w : Word) (i : Fin 6) :
    (eval 4 2 2 w).1 (position i) = position (run w i) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨s, k⟩ := b
    rw [eval, Prod.fst_mul, Perm.mul_apply, ih]
    exact signed_step (s, k) _

theorem moves_iff_run (a b c d : ZMod 4) (w : Word) :
    Moves reference 2 a b c d w ↔
      run w (main a) = main c ∧ run w (main b) = main d := by
  simp only [Moves, ← position_main, eval_position, position_injective.eq_iff]

end TDCSG.Physics.SharedClock

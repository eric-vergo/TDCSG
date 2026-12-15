/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.ThickClockPhase

open Real TDCSG.Physics.ThickClock TDCSG.Physics.SpinMask

#print axioms bay_dist
#print axioms shift
#print axioms active_iff
#print axioms escape
#print axioms exchange_spec
#print axioms seven
#print axioms acquire
#print axioms rigid
#print axioms moves_iff
#print axioms short
#print axioms five_le
#print axioms five_iff
#print axioms reverse_adjacent
#print axioms no_isolated
#print axioms singleton_iff
#print axioms uniform_pair
#print axioms uniform_acquire
#print axioms TDCSG.Physics.ThickClock.sharp

-- The closed radius-two test at a half-tick offset on a four-tick register.
private theorem square_test (j : ZMod 4) :
    Active (Circle.exp (-(π / 4))) 2 j ↔ j.val < 2 := by
  have h : Circle.exp (-(π / 4)) * ZMod.toCircle j =
      Circle.exp (-(π / 4) + 2 * π * (j.val / 4)) := by
    rw [Circle.exp_add, ZMod.toCircle_eq_circleExp]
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

example :
    (∃ w : Word, w.length = 7 ∧ Moves (Circle.exp (-(π / 4))) 2 (2 : ZMod 4) 3 3 2 w) ∧
      ∀ w, Moves (Circle.exp (-(π / 4))) 2 (2 : ZMod 4) 3 3 2 w → 7 ≤ w.length :=
  TDCSG.Physics.ThickClock.sharp (by norm_num) (by norm_num) (by decide)
    ((square_test 0).mpr (by decide)) ((square_test 1).mpr (by decide)) (by decide)
    (mt (square_test 2).mp (by decide)) (mt (square_test (2 + 1)).mp (by decide))

-- The original five-block word tolerates a nonzero interval with the same radius.
example (x : ℝ) (hx : |x| < min (width 2) (spacing 4 - width 2)) :
    Moves (Circle.exp x) 2 (2 : ZMod 4) 3 3 2
      (TDCSG.Physics.SensorBlocks.pair (2 : ZMod 4) 3 3 2) :=
  uniform_pair (by decide) (by norm_num) (by norm_num) (lt_min_iff.mp hx).1.le
    (lt_sub_iff_add_lt.mp (lt_min_iff.mp hx).2) (by decide) (by decide)

example : 0 < min (width 2) (spacing 4 - width 2) := by
  refine lt_min (width_pos (by norm_num)) (sub_pos.mpr ?_)
  rw [show spacing 4 = π / 2 by unfold spacing; norm_num; ring]
  exact Real.arccos_lt_pi_div_two.mpr (by norm_num)

-- Positive powers move to lower tick numbers, inverse powers to higher ones.
open TDCSG TDCSG.Physics.SensorBlocks in
example (u : Circle) :
    diskPerm 4 leftCenter 2 (site u (0 : ZMod 4)) = site u (3 : ZMod 4) ∧
    (diskPerm 4 leftCenter 2)⁻¹ (site u (0 : ZMod 4)) = site u (1 : ZMod 4) := by
  constructor
  · simpa only [zpow_one, show (0 : ZMod 4) - ((1 : ℤ) : ZMod 4) = 3 by decide] using
      shift (R := 2) (by norm_num) u (0 : ZMod 4) 1
  simpa only [zpow_neg_one, show (0 : ZMod 4) - ((-1 : ℤ) : ZMod 4) = 1 by decide] using
    shift (R := 2) (by norm_num) u (0 : ZMod 4) (-1)

-- Empty and full masks both forbid a change of directed separation.
example (u : Circle) (R : ℝ) (hR : 1 ≤ R) (hr : R < 3)
    (h : (∀ i : ZMod 4, Active u R i) ∨ ∀ i : ZMod 4, ¬ Active u R i) :
    ¬ ∃ w, Moves u R (2 : ZMod 4) 3 3 2 w := by
  rw [moves_iff hR hr (by decide) (by decide) (by decide)]
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  exact h.elim (fun he ↦ hj (he j)) (fun he ↦ he i hi)

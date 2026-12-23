/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.SharedClockSpin

open TDCSG.Family TDCSG.Physics.SharedClock TDCSG.Physics.SpinMask

#print axioms spinActive_iff
#print axioms eval_spinChart
#print axioms sign_spinRun
#print axioms relativeSpin_existsUnique
#print axioms tenSupport_basis
#print axioms spinTen_relative
#print axioms swaps_iff_run_ten
#print axioms relativeSpin_optimal

#eval ((List.finRange 32).map spinTenMask).eraseDups.length

-- A mask on a main tick and a bay, exercised with both spin coordinates.
example :
    ∃ w : Word, w.length = 10 ∧ ∀ (i : Fin 6) (v : SpinFiber),
      (eval 4 2 2 w).2 (position i, v) =
        (eval 4 2 2 ten).2 (position i, if i ∈ ({0, 5} : Finset (Fin 6)) then -v else v) := by
  exact ((relativeSpin_optimal {0, 5}).mpr (by decide)).1

-- Set bits 0, 2 and 3 to edit blocks 0, 2 and 4.
example : RelativeSpin (spinTen 13) ten {0, 5} := by
  rw [← show spinTenMask 13 = {0, 5} by decide +kernel]
  exact spinTen_relative 13

-- The positional request also determines the endpoints of the two bays.
example (w : Word) (h₁ : swapAt (-(Real.pi / 4)) w) (h₂ : swapAt (3 * Real.pi / 4) w) :
    (eval 4 2 2 w).1 (position 4) = position 5 := by
  rw [eval_position, (swaps_iff_run_ten w).mp ⟨h₁, h₂⟩ 4, show run ten 4 = 5 by decide]

-- A singleton is impossible even with an unbounded number of signed powers.
example : ¬ ∃ w : Word, RelativeSpin w ten {0} := by
  rintro ⟨w, hw⟩
  simpa [Nat.even_iff] using hw.even

-- Negative and redundant powers can be compared without any length assumption.
example :
    ∃! S, Even S.card ∧
      RelativeSpin
        [(true, -1), (false, -3), (true, 3), (false, -1), (true, -1), (false, 5),
          (true, 1), (false, 3), (true, 1), (false, 1), (true, 0), (false, 4)] ten S := by
  apply relativeSpin_existsUnique
  decide +kernel

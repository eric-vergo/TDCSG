/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.InfiniteOrder.Models

/-!
# Elements of infinite order in `GG 8 8 r r`

For every `r ≥ 197 / 100` the group `GG 8 8 r r` contains an element of infinite order.
Three words suffice; each exchanges two adjacent segments of a line whose lengths have an
irrational ratio. The claims about the disks are checked in integer arithmetic by
`TDCSG.InfiniteOrder.Line.check`, for the model `TDCSG.InfiniteOrder.modelEight`.

The group is infinite for every `r ≥ √(10 - 5√2) = 1.7114…`; the radii between the two bounds are
not covered here.

## Main statements

* `TDCSG.InfiniteOrder.exists_orderOf_eq_zero_eight`: the theorem for all these radii.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio

namespace TDCSG.InfiniteOrder

/-! ### Three lines -/

/-- A line and a word with `38` syllables for `1.9624 ≤ r ≤ 2.1414`. -/
noncomputable def lineEightLow : Line modelEight where
  P := ⟨0, 0, 0, 1⟩
  U := ⟨0, 0, 1, -1⟩
  N := 1
  word :=
    [(false, 1), (true, 1), (false, 1), (true, 1), (false, 4), (true, 5), (false, 3), (true, 7),
    (false, 6), (true, 7), (false, 7), (true, 7), (false, 1), (true, 4), (false, 5), (true, 7),
    (false, 1), (true, 7), (false, 2), (true, 1), (false, 7), (true, 1), (false, 1), (true, 7),
    (false, 7), (true, 7), (false, 1), (true, 1), (false, 1), (true, 7), (false, 7), (true, 7),
    (false, 1), (true, 1), (false, 7), (true, 7), (false, 6), (true, 1)]
  fwd := (-2, 2)
  bwd := (6, -4)

/-- The word of `TDCSG.InfiniteOrder.lineEightLow` moves the inner segment. -/
theorem check_lineEightLow : lineEightLow.check lineEightLow.fwd (.walk 38 .done)
    (Box.mk' modelEight ((0, 0) - lineEightLow.bwd) (0, 0) (6, -3) (some (2, 0)))
      lineEightLow.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineEightLow` moves the outer segment. -/
theorem check_lineEightLow' : lineEightLow.check (-lineEightLow.bwd) (.walk 38 .done)
    (Box.mk' modelEight (0, 0) ((0, 0) + lineEightLow.fwd) (6, -3) (some (2, 0)))
      lineEightLow.start = true := by
  decide +kernel

/-- A line and a word with `38` syllables for `2.0877 ≤ r ≤ 3.2863`. -/
noncomputable def lineEightMid : Line modelEight where
  P := ⟨-3, 1, 0, 0⟩
  U := ⟨0, 0, 1, -1⟩
  N := 1
  word :=
    [(false, 5), (true, 7), (false, 4), (true, 6), (false, 6), (true, 1), (false, 1), (true, 6),
    (false, 7), (true, 7), (false, 1), (true, 1), (false, 2), (true, 1), (false, 2), (true, 1),
    (false, 1), (true, 7), (false, 5), (true, 1), (false, 7), (true, 7), (false, 6), (true, 7),
    (false, 6), (true, 7), (false, 7), (true, 1), (false, 1), (true, 2), (false, 1), (true, 2),
    (false, 1), (true, 1), (false, 7), (true, 7), (false, 6), (true, 1)]
  fwd := (-2, 2)
  bwd := (6, -4)

/-- The word of `TDCSG.InfiniteOrder.lineEightMid` moves the inner segment. -/
theorem check_lineEightMid : lineEightMid.check lineEightMid.fwd (.walk 38 .done)
    (Box.mk' modelEight ((0, 0) - lineEightMid.bwd) (0, 0) (-5, 6) (some (42, -26)))
      lineEightMid.start = true := by
  decide +kernel

/-- The certificate for the outer segment of `TDCSG.InfiniteOrder.lineEightMid`. -/
def certEightMid' : Cert :=
  .cutX (-1, 1)
    (.cutX (3, -2)
      (.cutX (-7, 5)
        (.cutX (17, -12)
          (.cutX (-41, 29)
            (.walk 38 .done)
            (.walk 38 .done))
          (.walk 38 .done))
        (.walk 38 .done))
      (.walk 38 .done))
    (.walk 38 .done)

/-- The word of `TDCSG.InfiniteOrder.lineEightMid` moves the outer segment. -/
theorem check_lineEightMid' : lineEightMid.check (-lineEightMid.bwd) certEightMid'
    (Box.mk' modelEight (0, 0) ((0, 0) + lineEightMid.fwd) (-5, 6) (some (42, -26)))
      lineEightMid.start = true := by
  decide +kernel

/-- A line and a word with `18` syllables for `r ≥ 3.2728`. -/
noncomputable def lineEightHigh : Line modelEight where
  P := ⟨-4, 2, -3, 0⟩
  U := ⟨0, 0, 1, -1⟩
  N := 1
  word :=
    [(false, 4), (true, 4), (false, 5), (true, 1), (false, 1), (true, 5), (false, 6), (true, 1),
    (false, 2), (true, 2), (false, 4), (true, 7), (false, 7), (true, 6), (false, 7), (true, 7),
    (false, 1), (true, 6)]
  fwd := (-2, 2)
  bwd := (2, 0)

/-- The word of `TDCSG.InfiniteOrder.lineEightHigh` moves the inner segment. -/
theorem check_lineEightHigh : lineEightHigh.check lineEightHigh.fwd (.walk 18 .done)
    (Box.mk' modelEight ((0, 0) - lineEightHigh.bwd) (0, 0) (103, -68) none)
      lineEightHigh.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineEightHigh` moves the outer segment. -/
theorem check_lineEightHigh' : lineEightHigh.check (-lineEightHigh.bwd) (.walk 18 .done)
    (Box.mk' modelEight (0, 0) ((0, 0) + lineEightHigh.fwd) (103, -68) none)
      lineEightHigh.start = true := by
  decide +kernel

/-! ### Elements of infinite order -/

/-- For every `r ≥ 197 / 100` the group `GG 8 8 r r` contains an element of infinite order. -/
theorem exists_orderOf_eq_zero_eight {r : ℝ} (hr : 197 / 100 ≤ r) :
    ∃ g ∈ GG 8 8 r r, orderOf g = 0 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have h₀ : modelEight.val (lineEightLow.radiusSq (6, -3)) ≤ r ^ 2 := by
    have h : (1414213 / 1000000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show lineEightLow.radiusSq (6, -3) = (158, -109) by decide]
    have h' : modelEight.val (158, -109) = 158 - 109 * √2 := by
      simp only [Model.val, modelEight, Model.quadratic]
      push_cast
      ring
    rw [h']
    nlinarith
  rcases le_total (r ^ 2) (modelEight.val (lineEightLow.radiusSq (2, 0))) with h | h
  · exact ⟨_, wordPerm_mem_GG 8 r _, lineEightLow.orderOf_of_mem_range (by decide) (by decide)
      check_lineEightLow check_lineEightLow' hr0
      (by simpa [show lineEightLow.N = 1 from rfl] using h₀)
      (by simpa [show lineEightLow.N = 1 from rfl] using h)⟩
  replace h₀ := (modelEight.val_le_of_leB (show modelEight.leB (lineEightMid.radiusSq (-5, 6))
    (lineEightLow.radiusSq (2, 0)) = true by decide)).trans h
  clear h
  rcases le_total (r ^ 2) (modelEight.val (lineEightMid.radiusSq (42, -26))) with h | h
  · exact ⟨_, wordPerm_mem_GG 8 r _, lineEightMid.orderOf_of_mem_range (by decide) (by decide)
      check_lineEightMid check_lineEightMid' hr0
      (by simpa [show lineEightMid.N = 1 from rfl] using h₀)
      (by simpa [show lineEightMid.N = 1 from rfl] using h)⟩
  replace h₀ := (modelEight.val_le_of_leB (show modelEight.leB (lineEightHigh.radiusSq (103, -68))
    (lineEightMid.radiusSq (42, -26)) = true by decide)).trans h
  clear h
  exact ⟨_, wordPerm_mem_GG 8 r _, lineEightHigh.orderOf_of_le (by decide) check_lineEightHigh
    check_lineEightHigh' hr0 (by simpa [show lineEightHigh.N = 1 from rfl] using h₀)⟩

end TDCSG.InfiniteOrder

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.InfiniteOrder.Models

/-!
# Elements of infinite order in `GG 10 10 r r`

At the radius `r = √(4 - φ) = 1.5434…`, the least radius at which `GG 10 10 r r` is known to be
infinite (`TDCSG.Ten.infinite_GG`), the element "`a³`, then `b`" has infinite order: its powers
`37` and `56` exchange two adjacent segments of the critical chord whose lengths have ratio `φ`.
For every `r ≥ 43 / 25 = 1.72` the group `GG 10 10 r r` contains an element of infinite order,
given by one of three words. The claims about the disks are checked in integer arithmetic by
`TDCSG.InfiniteOrder.Line.check`, for the model `TDCSG.InfiniteOrder.modelTen`. The radii strictly
between `√(4 - φ)` and `43 / 25` are not covered here.

## Main statements

* `TDCSG.InfiniteOrder.orderOf_permB_mul_permA_cube`: at `r = √(4 - φ)` the element "`a³`, then
  `b`" has infinite order.
* `TDCSG.InfiniteOrder.exists_orderOf_eq_zero_ten`: for every `r ≥ 43 / 25` the group
  `GG 10 10 r r` contains an element of infinite order.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio

namespace TDCSG.InfiniteOrder

/-! ### The word `a³ b` on the critical chord -/

/-- The critical chord `τ ↦ τ ζ²` with the word `a³ b`. The segments have lengths `10 - 6 φ` and
`10 φ - 16`. -/
noncomputable def lineTenCrit : Line modelTen where
  P := ⟨0, 0, 0, 0⟩
  U := Ten.dirU
  N := 1
  word := [(false, 3), (true, 1)]
  fwd := (-16, 10)
  bwd := (10, -6)

/-- The certificate for the segment that moves backward. -/
def certTenCrit : Cert :=
  .cutX (4, -5)
    (.walk 49 <| .test
      (.walk 91 <| .test (.walk 90 .done) (.walk 30 .done))
      (.walk 31 <| .test (.walk 90 .done) (.walk 30 .done)))
    (.walk 10 <| .test
      (.walk 175 <| .test (.walk 165 .done) (.walk 65 .done))
      (.walk 75 <| .test (.walk 165 .done) (.walk 65 .done)))

/-- The `37`th power of the word moves the first segment forward. -/
theorem check_lineTenCrit : lineTenCrit.check lineTenCrit.fwd (.walk 74 .done)
    (Box.mk' modelTen ((12, -10) - lineTenCrit.bwd) (12, -10) (-1, 2) (some (-1, 2)))
      lineTenCrit.start = true := by
  decide +kernel

/-- Powers of the word move the second segment backward. -/
theorem check_lineTenCrit' : lineTenCrit.check (-lineTenCrit.bwd) certTenCrit
    (Box.mk' modelTen (12, -10) ((12, -10) + lineTenCrit.fwd) (-1, 2) (some (-1, 2)))
      lineTenCrit.start = true := by
  decide +kernel

/-- At `r = √(4 - φ)` the element "rotate the left disk by `-108°`, then the right disk by `-36°`"
of `GG 10 10 r r` has infinite order. -/
theorem orderOf_permB_mul_permA_cube :
    orderOf (permB 10 √(4 - φ) * permA 10 √(4 - φ) ^ 3) = 0 := by
  have h2 := Real.goldenRatio_lt_two
  have h0 : modelTen.val (lineTenCrit.radiusSq (-1, 2)) / lineTenCrit.N ^ 2 = √(4 - φ) ^ 2 := by
    have h' : modelTen.val (4, -1) = 4 - φ := by
      simp only [Model.val, modelTen, Model.golden]
      push_cast
      ring
    rw [show lineTenCrit.radiusSq (-1, 2) = (4, -1) by decide, show lineTenCrit.N = 1 from rfl,
      h', Real.sq_sqrt (by linarith)]
    simp
  have h := lineTenCrit.orderOf_of_mem_range (by decide) (by decide) check_lineTenCrit
    check_lineTenCrit' (Real.sqrt_nonneg (4 - φ)) h0.le h0.ge
  simpa [lineTenCrit, wordPerm, sylPerm] using h

/-! ### Three lines for larger radii -/

/-- A line and a word with `20` syllables for `1.7128 ≤ r ≤ 1.8014`. -/
noncomputable def lineTenLow : Line modelTen where
  P := ⟨0, -4, 2, -5⟩
  U := ⟨-1, 0, -1, -1⟩
  N := 1
  word :=
    [(false, 9), (true, 8), (false, 9), (true, 8), (false, 1), (true, 2), (false, 2), (true, 2),
    (false, 7), (true, 8), (false, 8), (true, 8), (false, 7), (true, 2), (false, 2), (true, 9),
    (false, 9), (true, 1), (false, 1), (true, 2)]
  fwd := (-6, 4)
  bwd := (-2, 2)

/-- The certificate for the inner segment of `TDCSG.InfiniteOrder.lineTenLow`. -/
def certTenLow : Cert :=
  .cutX (1, -1)
    (.walk 20 .done)
    (.cutX (-2, 1)
      (.walk 20 .done)
      (.cutX (3, -2)
        (.walk 20 .done)
        (.walk 20 .done)))

/-- The word of `TDCSG.InfiniteOrder.lineTenLow` moves the inner segment. -/
theorem check_lineTenLow : lineTenLow.check lineTenLow.fwd certTenLow
    (Box.mk' modelTen ((0, 0) - lineTenLow.bwd) (0, 0) (-17, 10) (some (-12, 7)))
      lineTenLow.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineTenLow` moves the outer segment. -/
theorem check_lineTenLow' : lineTenLow.check (-lineTenLow.bwd) (.walk 20 .done)
    (Box.mk' modelTen (0, 0) ((0, 0) + lineTenLow.fwd) (-17, 10) (some (-12, 7)))
      lineTenLow.start = true := by
  decide +kernel

/-- A line and a word with `28` syllables for `1.7946 ≤ r ≤ 2.7048`. -/
noncomputable def lineTenMid : Line modelTen where
  P := ⟨0, 0, 1, 0⟩
  U := ⟨1, 1, 0, 1⟩
  N := 1
  word :=
    [(false, 2), (true, 1), (false, 2), (true, 6), (false, 9), (true, 2), (false, 2), (true, 1),
    (false, 8), (true, 9), (false, 8), (true, 8), (false, 8), (true, 9), (false, 2), (true, 1),
    (false, 2), (true, 1), (false, 1), (true, 8), (false, 8), (true, 8), (false, 9), (true, 8),
    (false, 8), (true, 9), (false, 2), (true, 2)]
  fwd := (10, -6)
  bwd := (4, -2)

/-- The certificate for the inner segment of `TDCSG.InfiniteOrder.lineTenMid`. -/
def certTenMid : Cert :=
  .cutX (-2, 1)
    (.cutX (1, -1)
      (.walk 28 .done)
      (.walk 28 .done))
    (.walk 28 .done)

/-- The word of `TDCSG.InfiniteOrder.lineTenMid` moves the inner segment. -/
theorem check_lineTenMid : lineTenMid.check lineTenMid.fwd certTenMid
    (Box.mk' modelTen ((0, 0) - lineTenMid.bwd) (0, 0) (-19, 13) (some (10, -4)))
      lineTenMid.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineTenMid` moves the outer segment. -/
theorem check_lineTenMid' : lineTenMid.check (-lineTenMid.bwd) (.walk 28 .done)
    (Box.mk' modelTen (0, 0) ((0, 0) + lineTenMid.fwd) (-19, 13) (some (10, -4)))
      lineTenMid.start = true := by
  decide +kernel

/-- A line and a word with `26` syllables for `r ≥ 2.3630`. -/
noncomputable def lineTenHigh : Line modelTen where
  P := ⟨0, 0, 0, 0⟩
  U := ⟨1, 0, 1, 0⟩
  N := 1
  word :=
    [(false, 9), (true, 9), (false, 1), (true, 9), (false, 1), (true, 9), (false, 8), (true, 8),
    (false, 1), (true, 1), (false, 8), (true, 8), (false, 9), (true, 2), (false, 8), (true, 8),
    (false, 9), (true, 1), (false, 9), (true, 8), (false, 8), (true, 8), (false, 9), (true, 2),
    (false, 2), (true, 4)]
  fwd := (4, -2)
  bwd := (-6, 4)

/-- The word of `TDCSG.InfiniteOrder.lineTenHigh` moves the inner segment. -/
theorem check_lineTenHigh : lineTenHigh.check lineTenHigh.fwd (.walk 26 .done)
    (Box.mk' modelTen ((0, 0) - lineTenHigh.bwd) (0, 0) (3, 0) none) lineTenHigh.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineTenHigh` moves the outer segment. -/
theorem check_lineTenHigh' : lineTenHigh.check (-lineTenHigh.bwd) (.walk 26 .done)
    (Box.mk' modelTen (0, 0) ((0, 0) + lineTenHigh.fwd) (3, 0) none) lineTenHigh.start = true := by
  decide +kernel

/-! ### Elements of infinite order for larger radii -/

/-- For every `r ≥ 43 / 25` the group `GG 10 10 r r` contains an element of infinite order. -/
theorem exists_orderOf_eq_zero_ten {r : ℝ} (hr : 43 / 25 ≤ r) :
    ∃ g ∈ GG 10 10 r r, orderOf g = 0 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have h₀ : modelTen.val (lineTenLow.radiusSq (-17, 10)) ≤ r ^ 2 := by
    have h : (2236066 / 1000000 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show lineTenLow.radiusSq (-17, 10) = (1265, -780) by decide]
    have h' : modelTen.val (1265, -780) = 875 - 390 * √5 := by
      simp only [Model.val, modelTen, Model.golden, Real.goldenRatio]
      push_cast
      ring
    rw [h']
    nlinarith
  rcases le_total (r ^ 2) (modelTen.val (lineTenLow.radiusSq (-12, 7))) with h | h
  · exact ⟨_, wordPerm_mem_GG 10 r _, lineTenLow.orderOf_of_mem_range (by decide) (by decide)
      check_lineTenLow check_lineTenLow' hr0
      (by simpa [show lineTenLow.N = 1 from rfl] using h₀)
      (by simpa [show lineTenLow.N = 1 from rfl] using h)⟩
  replace h₀ := (modelTen.val_le_of_leB (show modelTen.leB (lineTenMid.radiusSq (-19, 13))
    (lineTenLow.radiusSq (-12, 7)) = true by decide)).trans h
  clear h
  rcases le_total (r ^ 2) (modelTen.val (lineTenMid.radiusSq (10, -4))) with h | h
  · exact ⟨_, wordPerm_mem_GG 10 r _, lineTenMid.orderOf_of_mem_range (by decide) (by decide)
      check_lineTenMid check_lineTenMid' hr0
      (by simpa [show lineTenMid.N = 1 from rfl] using h₀)
      (by simpa [show lineTenMid.N = 1 from rfl] using h)⟩
  replace h₀ := (modelTen.val_le_of_leB (show modelTen.leB (lineTenHigh.radiusSq (3, 0))
    (lineTenMid.radiusSq (10, -4)) = true by decide)).trans h
  clear h
  exact ⟨_, wordPerm_mem_GG 10 r _, lineTenHigh.orderOf_of_le (by decide) check_lineTenHigh
    check_lineTenHigh' hr0 (by simpa [show lineTenHigh.N = 1 from rfl] using h₀)⟩

end TDCSG.InfiniteOrder

end

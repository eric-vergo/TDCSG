/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.InfiniteOrder.Models

/-!
# Elements of infinite order in `GG 12 12 r r`

For every `r ≥ 39 / 20` the group `GG 12 12 r r` contains an element of infinite order.
Three words suffice; each exchanges two adjacent segments of a line whose lengths have an
irrational ratio. The claims about the disks are checked in integer arithmetic by
`TDCSG.InfiniteOrder.Line.check`, for the model `TDCSG.InfiniteOrder.modelTwelve`.

The group is infinite for every `r ≥ √(40 - 22√3) = 1.3760…`; the radii between the two bounds are
not covered here.

## Main statements

* `TDCSG.InfiniteOrder.exists_orderOf_eq_zero_twelve`: the theorem for all these radii.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio

namespace TDCSG.InfiniteOrder

/-! ### Three lines -/

/-- A line and a word with `30` syllables for `1.9418 ≤ r ≤ 2.2289`. -/
noncomputable def lineTwelveLow : Line modelTwelve where
  P := ⟨0, -3, 0, 0⟩
  U := ⟨-1, 1, 1, -1⟩
  N := 1
  word :=
    [(false, 1), (true, 9), (false, 11), (true, 1), (false, 1), (true, 1), (false, 1), (true, 11),
    (false, 11), (true, 1), (false, 10), (true, 9), (false, 3), (true, 11), (false, 1), (true, 4),
    (false, 1), (true, 9), (false, 6), (true, 7), (false, 6), (true, 3), (false, 11), (true, 11),
    (false, 1), (true, 1), (false, 1), (true, 1), (false, 2), (true, 3)]
  fwd := (-6, 4)
  bwd := (-2, 2)

/-- The certificate for the inner segment of `TDCSG.InfiniteOrder.lineTwelveLow`. -/
def certTwelveLow : Cert :=
  .cutX (1, -1)
    (.cutX (-1, 0)
      (.cutX (-3, 1)
        (.cutX (-10, 5)
          (.walk 30 .done)
          (.walk 30 .done))
        (.cutX (4, -3)
          (.walk 30 .done)
          (.walk 30 .done)))
      (.walk 30 .done))
    (.cutX (-2, 1)
      (.walk 30 .done)
      (.walk 30 .done))

/-- The word of `TDCSG.InfiniteOrder.lineTwelveLow` moves the inner segment. -/
theorem check_lineTwelveLow : lineTwelveLow.check lineTwelveLow.fwd certTwelveLow
    (Box.mk' modelTwelve ((0, 0) - lineTwelveLow.bwd) (0, 0) (-18, 15) (some (12, -2)))
      lineTwelveLow.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineTwelveLow` moves the outer segment. -/
theorem check_lineTwelveLow' : lineTwelveLow.check (-lineTwelveLow.bwd) (.walk 30 .done)
    (Box.mk' modelTwelve (0, 0) ((0, 0) + lineTwelveLow.fwd) (-18, 15) (some (12, -2)))
      lineTwelveLow.start = true := by
  decide +kernel

/-- A line and a word with `24` syllables for `2.0706 ≤ r ≤ 2.8820`. -/
noncomputable def lineTwelveMid : Line modelTwelve where
  P := ⟨0, -1, 0, -3⟩
  U := ⟨1, -1, 0, 1⟩
  N := 1
  word :=
    [(false, 10), (true, 11), (false, 4), (true, 1), (false, 8), (true, 11), (false, 11), (true,
    1), (false, 3), (true, 11), (false, 8), (true, 11), (false, 4), (true, 1), (false, 3), (true,
    1), (false, 1), (true, 1), (false, 1), (true, 11), (false, 11), (true, 1), (false, 2), (true,
    3)]
  fwd := (4, -2)
  bwd := (2, 0)

/-- The certificate for the inner segment of `TDCSG.InfiniteOrder.lineTwelveMid`. -/
def certTwelveMid : Cert :=
  .cutX (-1, 0)
    (.cutX (2, -2)
      (.walk 24 .done)
      (.walk 24 .done))
    (.walk 24 .done)

/-- The word of `TDCSG.InfiniteOrder.lineTwelveMid` moves the inner segment. -/
theorem check_lineTwelveMid : lineTwelveMid.check lineTwelveMid.fwd certTwelveMid
    (Box.mk' modelTwelve ((0, 0) - lineTwelveMid.bwd) (0, 0) (3, 4) (some (3, 5)))
      lineTwelveMid.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineTwelveMid` moves the outer segment. -/
theorem check_lineTwelveMid' : lineTwelveMid.check (-lineTwelveMid.bwd) (.walk 24 .done)
    (Box.mk' modelTwelve (0, 0) ((0, 0) + lineTwelveMid.fwd) (3, 4) (some (3, 5)))
      lineTwelveMid.start = true := by
  decide +kernel

/-- A line and a word with `18` syllables for `r ≥ 2.3681`. -/
noncomputable def lineTwelveHigh : Line modelTwelve where
  P := ⟨-1, -2, 0, 0⟩
  U := ⟨-1, 1, 1, -1⟩
  N := 1
  word :=
    [(false, 8), (true, 10), (false, 1), (true, 11), (false, 6), (true, 1), (false, 1), (true, 9),
    (false, 8), (true, 1), (false, 3), (true, 3), (false, 11), (true, 11), (false, 8), (true, 11),
    (false, 11), (true, 2)]
  fwd := (4, -2)
  bwd := (2, 0)

/-- The word of `TDCSG.InfiniteOrder.lineTwelveHigh` moves the inner segment. -/
theorem check_lineTwelveHigh : lineTwelveHigh.check lineTwelveHigh.fwd (.walk 18 .done)
    (Box.mk' modelTwelve ((0, 0) - lineTwelveHigh.bwd) (0, 0) (3, 3) none)
      lineTwelveHigh.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineTwelveHigh` moves the outer segment. -/
theorem check_lineTwelveHigh' : lineTwelveHigh.check (-lineTwelveHigh.bwd) (.walk 18 .done)
    (Box.mk' modelTwelve (0, 0) ((0, 0) + lineTwelveHigh.fwd) (3, 3) none)
      lineTwelveHigh.start = true := by
  decide +kernel

/-! ### Elements of infinite order -/

/-- For every `r ≥ 39 / 20` the group `GG 12 12 r r` contains an element of infinite order. -/
theorem exists_orderOf_eq_zero_twelve {r : ℝ} (hr : 39 / 20 ≤ r) :
    ∃ g ∈ GG 12 12 r r, orderOf g = 0 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have h₀ : modelTwelve.val (lineTwelveLow.radiusSq (-18, 15)) ≤ r ^ 2 := by
    have h : (1732050 / 1000000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show lineTwelveLow.radiusSq (-18, 15) = (3745, -2160) by decide]
    have h' : modelTwelve.val (3745, -2160) = 3745 - 2160 * √3 := by
      simp only [Model.val, modelTwelve, Model.quadratic]
      push_cast
      ring
    rw [h']
    nlinarith
  rcases le_total (r ^ 2) (modelTwelve.val (lineTwelveLow.radiusSq (12, -2))) with h | h
  · exact ⟨_, wordPerm_mem_GG 12 r _, lineTwelveLow.orderOf_of_mem_range (by decide) (by decide)
      check_lineTwelveLow check_lineTwelveLow' hr0
      (by simpa [show lineTwelveLow.N = 1 from rfl] using h₀)
      (by simpa [show lineTwelveLow.N = 1 from rfl] using h)⟩
  replace h₀ := (modelTwelve.val_le_of_leB (show modelTwelve.leB (lineTwelveMid.radiusSq (3, 4))
    (lineTwelveLow.radiusSq (12, -2)) = true by decide)).trans h
  clear h
  rcases le_total (r ^ 2) (modelTwelve.val (lineTwelveMid.radiusSq (3, 5))) with h | h
  · exact ⟨_, wordPerm_mem_GG 12 r _, lineTwelveMid.orderOf_of_mem_range (by decide) (by decide)
      check_lineTwelveMid check_lineTwelveMid' hr0
      (by simpa [show lineTwelveMid.N = 1 from rfl] using h₀)
      (by simpa [show lineTwelveMid.N = 1 from rfl] using h)⟩
  replace h₀ := (modelTwelve.val_le_of_leB (show modelTwelve.leB (lineTwelveHigh.radiusSq (3, 3))
    (lineTwelveMid.radiusSq (3, 5)) = true by decide)).trans h
  clear h
  exact ⟨_, wordPerm_mem_GG 12 r _, lineTwelveHigh.orderOf_of_le (by decide) check_lineTwelveHigh
    check_lineTwelveHigh' hr0 (by simpa [show lineTwelveHigh.N = 1 from rfl] using h₀)⟩

end TDCSG.InfiniteOrder

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.InfiniteOrder.Models

/-!
# Elements of infinite order in `GG 12 12 r r`

For every `r ≥ 17 / 10` the group `GG 12 12 r r` contains an element of infinite order.
Two words suffice; each exchanges two adjacent segments of a line whose lengths have an
irrational ratio. The claims about the disks are checked in integer arithmetic by
`TDCSG.InfiniteOrder.Line.check`, for the model `TDCSG.InfiniteOrder.modelTwelve`.

The group is infinite for every `r ≥ √(40 - 22√3) = 1.3765…`; the radii between the two bounds are
not covered here.

## Main statements

* `TDCSG.InfiniteOrder.exists_orderOf_eq_zero_twelve`: the theorem for all these radii.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio

namespace TDCSG.InfiniteOrder

/-! ### The lines -/

/-- A line and a word with `54` syllables for `1.6990 ≤ r ≤ 2.5061`. -/
noncomputable def lineTwelve₁ : Line modelTwelve where
  P := ⟨-2, 0, -3, 0⟩
  U := ⟨-1, 1, 1, -1⟩
  N := 1
  word :=
    [(false, 1), (true, 11), (false, 11), (true, 11), (false, 1), (true, 11), (false, 11), (true,
    1), (false, 1), (true, 2), (false, 1), (true, 1), (false, 1), (true, 8), (false, 1), (true,
    1), (false, 11), (true, 4), (false, 1), (true, 11), (false, 11), (true, 10), (false, 2),
    (true, 3), (false, 11), (true, 9), (false, 11), (true, 1), (false, 11), (true, 11), (false,
    1), (true, 11), (false, 11), (true, 1), (false, 11), (true, 11), (false, 1), (true, 11),
    (false, 11), (true, 1), (false, 1), (true, 1), (false, 11), (true, 11), (false, 1), (true, 1),
    (false, 1), (true, 11), (false, 11), (true, 1), (false, 11), (true, 11), (false, 1), (true,
    2)]
  fwd := (4, -2)
  bwd := (-6, 4)

/-- The word of `TDCSG.InfiniteOrder.lineTwelve₁` moves the inner segment. -/
theorem check_lineTwelve₁ : lineTwelve₁.check lineTwelve₁.fwd (.walk 54 .done)
    (Box.mk' modelTwelve ((0, 0) - lineTwelve₁.bwd) (0, 0) (-111, 70) (some (17, -3)))
      lineTwelve₁.start = true := by
  decide +kernel

/-- The certificate for the outer segment of `TDCSG.InfiniteOrder.lineTwelve₁`. -/
def certTwelve₁' : Cert :=
  .cutX (2, -1)
    (.cutX (-5, 3)
      (.walk 54 .done)
      (.walk 54 .done))
    (.walk 54 .done)

/-- The word of `TDCSG.InfiniteOrder.lineTwelve₁` moves the outer segment. -/
theorem check_lineTwelve₁' : lineTwelve₁.check (-lineTwelve₁.bwd) certTwelve₁'
    (Box.mk' modelTwelve (0, 0) ((0, 0) + lineTwelve₁.fwd) (-111, 70) (some (17, -3)))
      lineTwelve₁.start = true := by
  decide +kernel

/-- A line and a word with `18` syllables for `r ≥ 2.3681`. -/
noncomputable def lineTwelve₂ : Line modelTwelve where
  P := ⟨-1, -2, 0, 0⟩
  U := ⟨-1, 1, 1, -1⟩
  N := 1
  word :=
    [(false, 8), (true, 10), (false, 1), (true, 11), (false, 6), (true, 1), (false, 1), (true, 9),
    (false, 8), (true, 1), (false, 3), (true, 3), (false, 11), (true, 11), (false, 8), (true, 11),
    (false, 11), (true, 2)]
  fwd := (4, -2)
  bwd := (2, 0)

/-- The word of `TDCSG.InfiniteOrder.lineTwelve₂` moves the inner segment. -/
theorem check_lineTwelve₂ : lineTwelve₂.check lineTwelve₂.fwd (.walk 18 .done)
    (Box.mk' modelTwelve ((0, 0) - lineTwelve₂.bwd) (0, 0) (3, 3) none)
      lineTwelve₂.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineTwelve₂` moves the outer segment. -/
theorem check_lineTwelve₂' : lineTwelve₂.check (-lineTwelve₂.bwd) (.walk 18 .done)
    (Box.mk' modelTwelve (0, 0) ((0, 0) + lineTwelve₂.fwd) (3, 3) none)
      lineTwelve₂.start = true := by
  decide +kernel

/-! ### Elements of infinite order -/

/-- For every `r ≥ 17 / 10` the group `GG 12 12 r r` contains an element of infinite order. -/
theorem exists_orderOf_eq_zero_twelve {r : ℝ} (hr : 17 / 10 ≤ r) :
    ∃ g ∈ GG 12 12 r r, orderOf g = 0 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have h₀ : modelTwelve.val (lineTwelve₁.radiusSq (-111, 70)) ≤ r ^ 2 := by
    have h : (173205080 / 100000000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show lineTwelve₁.radiusSq (-111, 70) = (100687, -58130) by decide]
    have h' : modelTwelve.val (100687, -58130) = 100687 - 58130 * √3 := by
      simp only [Model.val, modelTwelve, Model.quadratic]
      push_cast
      ring
    rw [h']
    nlinarith
  rcases le_total (r ^ 2) (modelTwelve.val (lineTwelve₁.radiusSq (17, -3))) with h | h
  · exact ⟨_, wordPerm_mem_GG 12 r _, lineTwelve₁.orderOf_of_mem_range (by decide) (by decide)
      check_lineTwelve₁ check_lineTwelve₁' hr0
      (by simpa [show lineTwelve₁.N = 1 from rfl] using h₀)
      (by simpa [show lineTwelve₁.N = 1 from rfl] using h)⟩
  replace h₀ := (modelTwelve.val_le_of_leB (show modelTwelve.leB (lineTwelve₂.radiusSq (3, 3))
    (lineTwelve₁.radiusSq (17, -3)) = true by decide)).trans h
  clear h
  exact ⟨_, wordPerm_mem_GG 12 r _, lineTwelve₂.orderOf_of_le (by decide) check_lineTwelve₂
    check_lineTwelve₂' hr0 (by simpa [show lineTwelve₂.N = 1 from rfl] using h₀)⟩

end TDCSG.InfiniteOrder

end

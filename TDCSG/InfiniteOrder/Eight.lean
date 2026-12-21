/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.InfiniteOrder.Models

/-!
# Elements of infinite order in `GG 8 8 r r`

For every `r ≥ 191 / 100` the group `GG 8 8 r r` contains an element of infinite order.
Four words suffice; each exchanges two adjacent segments of a line whose lengths have an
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

/-! ### The lines -/

/-- A line and a word with `28` syllables for `1.9097 ≤ r ≤ 1.9716`. -/
noncomputable def lineEight₁ : Line modelEight where
  P := ⟨-1, 0, -3, 0⟩
  U := ⟨1, 0, 0, 1⟩
  N := 1
  word :=
    [(false, 1), (true, 2), (false, 1), (true, 5), (false, 1), (true, 1), (false, 7), (true, 7),
    (false, 1), (true, 4), (false, 6), (true, 1), (false, 1), (true, 7), (false, 7), (true, 1),
    (false, 2), (true, 5), (false, 7), (true, 6), (false, 7), (true, 6), (false, 1), (true, 1),
    (false, 1), (true, 7), (false, 7), (true, 1)]
  fwd := (6, -4)
  bwd := (4, -2)

/-- The certificate for the inner segment of `TDCSG.InfiniteOrder.lineEight₁`. -/
def certEight₁ : Cert :=
  .cutX (-2, 1)
    (.walk 28 .done)
    (.cutX (4, -3)
      (.walk 28 .done)
      (.cutX (-3, 2)
        (.walk 28 .done)
        (.cutX (7, -5)
          (.walk 28 .done)
          (.walk 28 .done))))

/-- The word of `TDCSG.InfiniteOrder.lineEight₁` moves the inner segment. -/
theorem check_lineEight₁ : lineEight₁.check lineEight₁.fwd certEight₁
    (Box.mk' modelEight ((0, 0) - lineEight₁.bwd) (0, 0) (24, -13) (some (34, -20)))
      lineEight₁.start = true := by
  decide +kernel

/-- The certificate for the outer segment of `TDCSG.InfiniteOrder.lineEight₁`. -/
def certEight₁' : Cert :=
  .cutX (3, -2)
    (.walk 28 .done)
    (.cutX (-4, 3)
      (.walk 28 .done)
      (.walk 28 .done))

/-- The word of `TDCSG.InfiniteOrder.lineEight₁` moves the outer segment. -/
theorem check_lineEight₁' : lineEight₁.check (-lineEight₁.bwd) certEight₁'
    (Box.mk' modelEight (0, 0) ((0, 0) + lineEight₁.fwd) (24, -13) (some (34, -20)))
      lineEight₁.start = true := by
  decide +kernel

/-- A line and a word with `38` syllables for `1.9624 ≤ r ≤ 2.1414`. -/
noncomputable def lineEight₂ : Line modelEight where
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

/-- The word of `TDCSG.InfiniteOrder.lineEight₂` moves the inner segment. -/
theorem check_lineEight₂ : lineEight₂.check lineEight₂.fwd (.walk 38 .done)
    (Box.mk' modelEight ((0, 0) - lineEight₂.bwd) (0, 0) (6, -3) (some (2, 0)))
      lineEight₂.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineEight₂` moves the outer segment. -/
theorem check_lineEight₂' : lineEight₂.check (-lineEight₂.bwd) (.walk 38 .done)
    (Box.mk' modelEight (0, 0) ((0, 0) + lineEight₂.fwd) (6, -3) (some (2, 0)))
      lineEight₂.start = true := by
  decide +kernel

/-- A line and a word with `38` syllables for `2.0877 ≤ r ≤ 3.2863`. -/
noncomputable def lineEight₃ : Line modelEight where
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

/-- The word of `TDCSG.InfiniteOrder.lineEight₃` moves the inner segment. -/
theorem check_lineEight₃ : lineEight₃.check lineEight₃.fwd (.walk 38 .done)
    (Box.mk' modelEight ((0, 0) - lineEight₃.bwd) (0, 0) (-5, 6) (some (42, -26)))
      lineEight₃.start = true := by
  decide +kernel

/-- The certificate for the outer segment of `TDCSG.InfiniteOrder.lineEight₃`. -/
def certEight₃' : Cert :=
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

/-- The word of `TDCSG.InfiniteOrder.lineEight₃` moves the outer segment. -/
theorem check_lineEight₃' : lineEight₃.check (-lineEight₃.bwd) certEight₃'
    (Box.mk' modelEight (0, 0) ((0, 0) + lineEight₃.fwd) (-5, 6) (some (42, -26)))
      lineEight₃.start = true := by
  decide +kernel

/-- A line and a word with `18` syllables for `r ≥ 3.2728`. -/
noncomputable def lineEight₄ : Line modelEight where
  P := ⟨-4, 2, -3, 0⟩
  U := ⟨0, 0, 1, -1⟩
  N := 1
  word :=
    [(false, 4), (true, 4), (false, 5), (true, 1), (false, 1), (true, 5), (false, 6), (true, 1),
    (false, 2), (true, 2), (false, 4), (true, 7), (false, 7), (true, 6), (false, 7), (true, 7),
    (false, 1), (true, 6)]
  fwd := (-2, 2)
  bwd := (2, 0)

/-- The word of `TDCSG.InfiniteOrder.lineEight₄` moves the inner segment. -/
theorem check_lineEight₄ : lineEight₄.check lineEight₄.fwd (.walk 18 .done)
    (Box.mk' modelEight ((0, 0) - lineEight₄.bwd) (0, 0) (103, -68) none)
      lineEight₄.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineEight₄` moves the outer segment. -/
theorem check_lineEight₄' : lineEight₄.check (-lineEight₄.bwd) (.walk 18 .done)
    (Box.mk' modelEight (0, 0) ((0, 0) + lineEight₄.fwd) (103, -68) none)
      lineEight₄.start = true := by
  decide +kernel

/-! ### Elements of infinite order -/

/-- For every `r ≥ 191 / 100` the group `GG 8 8 r r` contains an element of infinite order. -/
theorem exists_orderOf_eq_zero_eight {r : ℝ} (hr : 191 / 100 ≤ r) :
    ∃ g ∈ GG 8 8 r r, orderOf g = 0 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have h₀ : modelEight.val (lineEight₁.radiusSq (24, -13)) ≤ r ^ 2 := by
    have h : (141421356 / 100000000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show lineEight₁.radiusSq (24, -13) = (3163, -2234) by decide]
    have h' : modelEight.val (3163, -2234) = 3163 - 2234 * √2 := by
      simp only [Model.val, modelEight, Model.quadratic]
      push_cast
      ring
    rw [h']
    nlinarith
  rcases le_total (r ^ 2) (modelEight.val (lineEight₁.radiusSq (34, -20))) with h | h
  · exact ⟨_, wordPerm_mem_GG 8 r _, lineEight₁.orderOf_of_mem_range (by decide) (by decide)
      check_lineEight₁ check_lineEight₁' hr0
      (by simpa [show lineEight₁.N = 1 from rfl] using h₀)
      (by simpa [show lineEight₁.N = 1 from rfl] using h)⟩
  replace h₀ := (modelEight.val_le_of_leB (show modelEight.leB (lineEight₂.radiusSq (6, -3))
    (lineEight₁.radiusSq (34, -20)) = true by decide)).trans h
  clear h
  rcases le_total (r ^ 2) (modelEight.val (lineEight₂.radiusSq (2, 0))) with h | h
  · exact ⟨_, wordPerm_mem_GG 8 r _, lineEight₂.orderOf_of_mem_range (by decide) (by decide)
      check_lineEight₂ check_lineEight₂' hr0
      (by simpa [show lineEight₂.N = 1 from rfl] using h₀)
      (by simpa [show lineEight₂.N = 1 from rfl] using h)⟩
  replace h₀ := (modelEight.val_le_of_leB (show modelEight.leB (lineEight₃.radiusSq (-5, 6))
    (lineEight₂.radiusSq (2, 0)) = true by decide)).trans h
  clear h
  rcases le_total (r ^ 2) (modelEight.val (lineEight₃.radiusSq (42, -26))) with h | h
  · exact ⟨_, wordPerm_mem_GG 8 r _, lineEight₃.orderOf_of_mem_range (by decide) (by decide)
      check_lineEight₃ check_lineEight₃' hr0
      (by simpa [show lineEight₃.N = 1 from rfl] using h₀)
      (by simpa [show lineEight₃.N = 1 from rfl] using h)⟩
  replace h₀ := (modelEight.val_le_of_leB (show modelEight.leB (lineEight₄.radiusSq (103, -68))
    (lineEight₃.radiusSq (42, -26)) = true by decide)).trans h
  clear h
  exact ⟨_, wordPerm_mem_GG 8 r _, lineEight₄.orderOf_of_le (by decide) check_lineEight₄
    check_lineEight₄' hr0 (by simpa [show lineEight₄.N = 1 from rfl] using h₀)⟩

end TDCSG.InfiniteOrder

end

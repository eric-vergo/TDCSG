/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.CriticalRadius.Five
public import TDCSG.InfiniteOrder.Models

/-!
# Elements of infinite order in `GG 5 5 r r`

For every radius `r ≥ √(3 + φ)`, that is, whenever `GG 5 5 r r` is infinite, the group contains an
element of infinite order. Three words suffice: `a b²` for `√(3 + φ) ≤ r ≤ 2.5539`, a word with
`36` syllables for `2.5534 ≤ r ≤ 3` and a word with `34` syllables for all `r ≥ 2.9149`. Each acts
on a line, by itself or through its powers, as the exchange of two adjacent segments whose lengths
have ratio `φ` or `φ⁻¹`. The claims about the disks are checked in integer arithmetic by
`TDCSG.InfiniteOrder.Line.check`.

The paper arXiv:2302.12950 states without proof, before its Theorem 2, that the single element
`a b⁻¹` moves points of the critical chord as an irrational rotation at `r = √(3 + φ)`; this is
`TDCSG.InfiniteOrder.orderOf_permB_inv_mul_permA`. The paper also asks whether every infinite
two-disk group contains an element of infinite order; `TDCSG.InfiniteOrder.infinite_GG_five_iff`
answers this for the groups `GG 5 5 r r`.

## Main statements

* `TDCSG.InfiniteOrder.orderOf_permB_sq_mul_permA`: at `r = √(3 + φ)` the element "`a`, then `b²`"
  has infinite order.
* `TDCSG.InfiniteOrder.orderOf_permB_inv_mul_permA`: so has "`a`, then `b⁻¹`".
* `TDCSG.InfiniteOrder.exists_orderOf_eq_zero_five`: for every `r ≥ √(3 + φ)` the group
  `GG 5 5 r r` has an element of infinite order.
* `TDCSG.InfiniteOrder.infinite_GG_five_iff`: `GG 5 5 r r` is infinite if and only if it has an
  element of infinite order.
-/

@[expose] public section

open Complex
open scoped goldenRatio

namespace TDCSG.InfiniteOrder

open Five Five.Cyc

/-! ### The word `a b²` on the critical chord -/

/-- The critical chord `τ ↦ τ E`, `E = ζ - ζ²`, with the word `a b²`. The segments have lengths `2`
and `2 φ - 2`. -/
noncomputable def lineLow : Line modelFive where
  P := ⟨0, 0, 0, 0⟩
  U := pointE
  N := 1
  word := [(false, 1), (true, 2)]
  fwd := (-2, 2)
  bwd := (2, 0)

/-- The certificate for the segment inside the left disk. -/
def certLow : Cert :=
  .cutX (-1, 0)
    (.cutX (0, -1)
      (.cutY (2, -1)
        (.walk 1 <| .test
          (.walk 9 <| .test (.walk 22 .done) (.walk 14 .done))
          (.walk 1 <| .test (.walk 22 .done) (.walk 14 .done)))
        (.walk 8 .done))
      (.walk 8 .done))
    (.cutX (1, -1) (.walk 8 .done)
      (.cutX (-2, 1) (.walk 8 .done)
        (.cutX (3, -2) (.walk 8 .done)
          (.cutX (-5, 3) (.walk 8 .done)
            (.cutX (8, -5) (.walk 8 .done) (.walk 8 .done))))))

/-- The certificate for the segment outside the left disk. -/
def certLow' : Cert :=
  .cutY (2, 1) (.walk 12 .done)
    (.cutX (-1, 1) (.walk 12 .done)
      (.cutX (1, 0)
        (.cutX (4, -2) (.walk 12 .done)
          (.cutX (-4, 3) (.walk 12 .done)
            (.cutX (9, -5) (.walk 12 .done) (.walk 50 .done))))
        (.cutX (6, -3) (.walk 50 .done) (.walk 50 .done))))

/-- The certificate `TDCSG.InfiniteOrder.certLow` is valid for `1 ≤ c ≤ 24 - 14 φ`. -/
theorem check_certLow : lineLow.check lineLow.fwd certLow
    (Box.mk' modelFive ((0, 0) - lineLow.bwd) (0, 0) (1, 0) (some (24, -14)))
      lineLow.start = true := by
  decide +kernel

/-- The certificate `TDCSG.InfiniteOrder.certLow'` is valid for `1 ≤ c ≤ 24 - 14 φ`. -/
theorem check_certLow' : lineLow.check (-lineLow.bwd) certLow'
    (Box.mk' modelFive (0, 0) ((0, 0) + lineLow.fwd) (1, 0) (some (24, -14)))
      lineLow.start = true := by
  decide +kernel

/-! ### The word `a b⁻¹` on the critical chord -/

/-- The critical chord with the word `a b⁻¹`. The segments have lengths `4 - 2 φ` and
`2 φ - 2`. -/
noncomputable def lineInv : Line modelFive where
  P := ⟨0, 0, 0, 0⟩
  U := pointE
  N := 1
  word := [(false, 1), (true, 4)]
  fwd := (-2, 2)
  bwd := (4, -2)

/-- The certificate for the segment that moves forward. -/
def certInv : Cert :=
  .cutX (0, -1)
    (.walk 1 <| .test
      (.walk 9 <| .test (.walk 18 .done) (.walk 10 .done))
      (.walk 1 <| .test (.walk 18 .done) (.walk 10 .done)))
    (.walk 10 <| .test
      (.walk 9 <| .test (.walk 9 .done) (.walk 1 .done))
      (.walk 1 <| .test (.walk 9 .done) (.walk 1 .done)))

/-- The certificate `TDCSG.InfiniteOrder.certInv` is valid for `c = 1`. -/
theorem check_certInv : lineInv.check lineInv.fwd certInv
    (Box.mk' modelFive ((2, -2) - lineInv.bwd) (2, -2) (1, 0) (some (1, 0)))
      lineInv.start = true := by
  decide +kernel

/-- The other segment needs no cuts. -/
theorem check_certInv' : lineInv.check (-lineInv.bwd) (.walk 18 .done)
    (Box.mk' modelFive (2, -2) ((2, -2) + lineInv.fwd) (1, 0) (some (1, 0)))
      lineInv.start = true := by
  decide +kernel

/-! ### Two words for larger radii -/

/-- A line and a word with `36` syllables for `2.5534 ≤ r ≤ 3`. The word exchanges two segments
whose lengths have ratio `φ`. -/
noncomputable def lineMid : Line modelFive where
  P := ⟨-1, 0, 0, -3⟩
  U := ⟨-12, -2, -6, -10⟩
  N := 1
  word :=
    [(false, 4), (true, 4), (false, 1), (true, 4), (false, 4), (true, 3), (false, 2), (true, 1),
    (false, 3), (true, 4), (false, 4), (true, 1), (false, 1), (true, 1), (false, 1), (true, 4),
    (false, 3), (true, 2), (false, 1), (true, 1), (false, 1), (true, 1), (false, 2), (true, 1),
    (false, 2), (true, 1), (false, 1), (true, 4), (false, 4), (true, 3), (false, 4), (true, 3),
    (false, 4), (true, 4), (false, 4), (true, 1)]
  fwd := (0, 1)
  bwd := (1, 0)

/-- The word of `TDCSG.InfiniteOrder.lineMid` moves the inner segment for `4 - 3 φ ≤ c ≤ 0`. -/
theorem check_lineMid : lineMid.check lineMid.fwd (.walk 36 .done)
    (Box.mk' modelFive ((0, 0) - lineMid.bwd) (0, 0) (4, -3) (some (0, 0)))
      lineMid.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineMid` moves the outer segment for `4 - 3 φ ≤ c ≤ 0`. -/
theorem check_lineMid' : lineMid.check (-lineMid.bwd) (.walk 36 .done)
    (Box.mk' modelFive (0, 0) ((0, 0) + lineMid.fwd) (4, -3) (some (0, 0)))
      lineMid.start = true := by
  decide +kernel

/-- A line and a word with `34` syllables for all `r ≥ 2.9149`. The word exchanges two segments
whose lengths have ratio `φ`. -/
noncomputable def lineHigh : Line modelFive where
  P := ⟨1, 0, 3, 1⟩
  U := ⟨10, 6, 2, 12⟩
  N := 1
  word :=
    [(false, 2), (true, 2), (false, 1), (true, 1), (false, 2), (true, 4), (false, 1), (true, 1),
    (false, 4), (true, 4), (false, 4), (true, 4), (false, 1), (true, 2), (false, 1), (true, 4),
    (false, 1), (true, 3), (false, 1), (true, 1), (false, 4), (true, 4), (false, 4), (true, 3),
    (false, 4), (true, 4), (false, 4), (true, 1), (false, 1), (true, 1), (false, 4), (true, 4),
    (false, 4), (true, 3)]
  fwd := (1, 0)
  bwd := (0, 1)

/-- The word of `TDCSG.InfiniteOrder.lineHigh` moves the inner segment for all `c ≥ 3 + 3 φ`. -/
theorem check_lineHigh : lineHigh.check lineHigh.fwd (.walk 34 .done)
    (Box.mk' modelFive ((0, 0) - lineHigh.bwd) (0, 0) (3, 3) none) lineHigh.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineHigh` moves the outer segment for all `c ≥ 3 + 3 φ`. -/
theorem check_lineHigh' : lineHigh.check (-lineHigh.bwd) (.walk 34 .done)
    (Box.mk' modelFive (0, 0) ((0, 0) + lineHigh.fwd) (3, 3) none) lineHigh.start = true := by
  decide +kernel

/-! ### Elements of infinite order -/

/-- The value of a pair of integers in the model of order `5`. -/
theorem modelFive_val (p : ℤ × ℤ) : modelFive.val p = p.1 + p.2 * φ := rfl

/-- For `√(3 + φ) ≤ r` and `r ^ 2 ≤ 2741 - 1690 φ`, that is, up to `r = 2.5539…`, the
element "`a`, then `b²`" has infinite order. -/
theorem orderOf_wordPerm_low {r : ℝ} (hr : √(3 + φ) ≤ r)
    (hr' : r ^ 2 ≤ modelFive.val (lineLow.radiusSq (24, -14))) :
    orderOf (wordPerm 5 r [(false, 1), (true, 2)]) = 0 := by
  have h0 : lineLow.radiusSq (1, 0) = (3, 1) := by decide
  have hN : lineLow.N = 1 := rfl
  refine lineLow.orderOf_of_mem_range (by decide) (by decide) check_certLow check_certLow'
    ((Real.sqrt_nonneg _).trans hr) ?_ (by simpa [hN] using hr')
  rw [h0, hN, modelFive_val]
  simpa using sq_le_of_sqrt_le (by positivity) hr

/-- **An element of infinite order at the critical radius.** At `r = √(3 + φ)` the element
"rotate the left disk by `-72°`, then the right disk by `-144°`" of `GG 5 5 r r` has infinite
order. -/
theorem orderOf_permB_sq_mul_permA :
    orderOf (permB 5 √(3 + φ) ^ 2 * permA 5 √(3 + φ)) = 0 := by
  have h := orderOf_wordPerm_low le_rfl (by
    have : modelFive.leB (3, 1) (lineLow.radiusSq (24, -14)) = true := by decide
    rw [Real.sq_sqrt (by positivity)]
    simpa [modelFive_val] using modelFive.val_le_of_leB this)
  simpa [wordPerm, sylPerm] using h

/-- At `r = √(3 + φ)` the element "`a`, then `b⁻¹`" of `GG 5 5 r r` has infinite order. -/
theorem orderOf_permB_inv_mul_permA :
    orderOf ((permB 5 √(3 + φ))⁻¹ * permA 5 √(3 + φ)) = 0 := by
  have h0 : modelFive.val (lineInv.radiusSq (1, 0)) / lineInv.N ^ 2 = √(3 + φ) ^ 2 := by
    rw [show lineInv.radiusSq (1, 0) = (3, 1) by decide, show lineInv.N = 1 from rfl,
      modelFive_val, Real.sq_sqrt (by positivity)]
    simp
  have h := lineInv.orderOf_of_mem_range (by decide) (by decide) check_certInv check_certInv'
    (Real.sqrt_nonneg (3 + φ)) h0.le h0.ge
  have hb : permB 5 √(3 + φ) ^ 4 = (permB 5 √(3 + φ))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    ext1 z
    rw [← Equiv.Perm.iterate_eq_pow]
    exact congrFun (iterate_genB_self (n := 5) (by norm_num) _) z
  simpa [lineInv, wordPerm, sylPerm, hb] using h

/-- **Elements of infinite order at every radius with an infinite group.** For every
`r ≥ √(3 + φ)` the group `GG 5 5 r r` contains an element of infinite order. -/
theorem exists_orderOf_eq_zero_five {r : ℝ} (hr : √(3 + φ) ≤ r) :
    ∃ g ∈ GG 5 5 r r, orderOf g = 0 := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  rcases le_total (r ^ 2) (modelFive.val (lineLow.radiusSq (24, -14))) with h | h
  · exact ⟨_, wordPerm_mem_GG 5 r _, orderOf_wordPerm_low hr h⟩
  rcases le_total (r ^ 2) (modelFive.val (lineMid.radiusSq (0, 0))) with h' | h'
  · have hN : lineMid.N = 1 := rfl
    have h₀ : modelFive.leB (lineMid.radiusSq (4, -3)) (lineLow.radiusSq (24, -14)) = true := by
      decide
    exact ⟨_, wordPerm_mem_GG 5 r _, lineMid.orderOf_of_mem_range (by decide) (by decide)
      check_lineMid check_lineMid' hr0
      (by simpa [hN] using (modelFive.val_le_of_leB h₀).trans h) (by simpa [hN] using h')⟩
  · have hN : lineHigh.N = 1 := rfl
    have h₀ : modelFive.leB (lineHigh.radiusSq (3, 3)) (lineMid.radiusSq (0, 0)) = true := by
      decide
    exact ⟨_, wordPerm_mem_GG 5 r _, lineHigh.orderOf_of_le (by decide) check_lineHigh
      check_lineHigh' hr0 (by simpa [hN] using (modelFive.val_le_of_leB h₀).trans h')⟩

/-- The group `GG 5 5 r r` is infinite if and only if it contains an element of infinite order. -/
theorem infinite_GG_five_iff (r : ℝ) :
    Infinite (GG 5 5 r r) ↔ ∃ g ∈ GG 5 5 r r, orderOf g = 0 := by
  refine ⟨fun h ↦ exists_orderOf_eq_zero_five (not_lt.1 fun hr ↦ ?_), fun ⟨g, hg, h⟩ ↦ ?_⟩
  · exact not_finite_iff_infinite.2 h ((CriticalRadius.finite_GG_five_iff r).2 hr)
  · refine not_finite_iff_infinite.1 fun hf ↦ ?_
    have := orderOf_pos (⟨g, hg⟩ : GG 5 5 r r)
    rw [← Subgroup.orderOf_coe, h] at this
    exact this.false

end TDCSG.InfiniteOrder

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.CriticalRadius.Five
public import TDCSG.InfiniteOrder.Certificate

/-!
# Elements of infinite order in `GG 5 5 r r`

For every radius `r ≥ √(3 + φ)`, that is, whenever `GG 5 5 r r` is infinite, the group contains an
element of infinite order. Three words suffice: `a b²` for `√(3 + φ) ≤ r ≤ 2.55`, a word with `36`
syllables for `2.56 ≤ r ≤ 3` and a word with `34` syllables for all `r ≥ 2.92`; the exact ranges
overlap. Each acts on a line, by itself or through its powers, as the exchange of two adjacent
segments whose lengths have ratio `φ` or `φ⁻¹`. The claims about the disks are checked in integer
arithmetic by `TDCSG.InfiniteOrder.Line.check`.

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
def lineLow : Line where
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
    (Box.mk' ((0, 0) - lineLow.bwd) (0, 0) (1, 0) (some (24, -14))) lineLow.start = true := by
  decide +kernel

/-- The certificate `TDCSG.InfiniteOrder.certLow'` is valid for `1 ≤ c ≤ 24 - 14 φ`. -/
theorem check_certLow' : lineLow.check (-lineLow.bwd) certLow'
    (Box.mk' (0, 0) ((0, 0) + lineLow.fwd) (1, 0) (some (24, -14))) lineLow.start = true := by
  decide +kernel

/-! ### The word `a b⁻¹` on the critical chord -/

/-- The critical chord with the word `a b⁻¹`. The segments have lengths `4 - 2 φ` and
`2 φ - 2`. -/
def lineInv : Line where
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
    (Box.mk' ((2, -2) - lineInv.bwd) (2, -2) (1, 0) (some (1, 0))) lineInv.start = true := by
  decide +kernel

/-- The other segment needs no cuts. -/
theorem check_certInv' : lineInv.check (-lineInv.bwd) (.walk 18 .done)
    (Box.mk' (2, -2) ((2, -2) + lineInv.fwd) (1, 0) (some (1, 0))) lineInv.start = true := by
  decide +kernel

/-! ### Two words for larger radii -/

/-- A line and a word with `36` syllables for `2.56 ≤ r ≤ 3`. The word exchanges two segments
whose lengths have ratio `φ`. -/
def lineMid : Line where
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
    (Box.mk' ((0, 0) - lineMid.bwd) (0, 0) (4, -3) (some (0, 0))) lineMid.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineMid` moves the outer segment for `4 - 3 φ ≤ c ≤ 0`. -/
theorem check_lineMid' : lineMid.check (-lineMid.bwd) (.walk 36 .done)
    (Box.mk' (0, 0) ((0, 0) + lineMid.fwd) (4, -3) (some (0, 0))) lineMid.start = true := by
  decide +kernel

/-- A line and a word with `34` syllables for all `r ≥ 2.92`. The word exchanges two segments
whose lengths have ratio `φ`. -/
def lineHigh : Line where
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
    (Box.mk' ((0, 0) - lineHigh.bwd) (0, 0) (3, 3) none) lineHigh.start = true := by
  decide +kernel

/-- The word of `TDCSG.InfiniteOrder.lineHigh` moves the outer segment for all `c ≥ 3 + 3 φ`. -/
theorem check_lineHigh' : lineHigh.check (-lineHigh.bwd) (.walk 34 .done)
    (Box.mk' (0, 0) ((0, 0) + lineHigh.fwd) (3, 3) none) lineHigh.start = true := by
  decide +kernel

/-! ### Elements of infinite order -/

/-- A lattice point of positive squared absolute value is not `0`. -/
theorem embed_ne_zero_of_nsq {v : Cyc} (h : 0 < val (nsq v)) : embed v ≠ 0 := by
  rintro h0
  simp [val_nsq, h0] at h

/-- The number `φ / 1` is irrational. -/
theorem irrational_ratio : Irrational (val (0, 1) / val (1, 0)) := by
  simpa [val] using Real.goldenRatio_irrational

/-- The number `1 / φ` is irrational. -/
theorem irrational_ratio_inv : Irrational (val (1, 0) / val (0, 1)) := by
  simpa [val] using Real.goldenRatio_irrational.inv

/-- For `√(3 + φ) ≤ r` and `r² ≤ 1 + (24 - 14 φ) (2 φ - 1) + (24 - 14 φ)² (3 - φ)`, which is about
`2.554²`, the element "`a`, then `b²`" has infinite order. -/
theorem orderOf_wordPerm_low {r : ℝ} (hr : √(3 + φ) ≤ r)
    (hr' : r ^ 2 ≤ val (nsq (lineLow.B + lin lineLow.U (24, -14)))) :
    orderOf (wordPerm r [(false, 1), (true, 2)]) = 0 := by
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  have h0 : nsq (lineLow.B + lin lineLow.U (1, 0)) = (3, 1) := by decide
  have hN : lineLow.N = 1 := rfl
  obtain ⟨c, hc₀, hc₁, rfl⟩ := lineLow.exists_radius_eq (c₀ := (1, 0)) (c₁ := (24, -14))
    (by decide) ((Real.sqrt_nonneg _).trans hr)
    (by rw [h0, hN]; simpa [val] using sq_le_of_sqrt_le (by linarith) hr)
    (by rw [hN]; simpa using hr')
  refine lineLow.orderOf_wordPerm one_ne_zero embed_pointE_ne_zero ?_ ?_ ?_ check_certLow
    check_certLow' hc₀ (by simpa using hc₁)
  · simp only [lineLow, val]; push_cast; linarith
  · simp [lineLow, val]
  · have : val lineLow.bwd / val lineLow.fwd = φ := by
      have h3 : (-2 + 2 * φ : ℝ) ≠ 0 := by linarith
      simp only [lineLow, val]
      push_cast
      rw [zero_mul, add_zero, div_eq_iff h3]
      linear_combination (-2) * Real.goldenRatio_sq
    rw [this]
    exact Real.goldenRatio_irrational

/-- **An element of infinite order at the critical radius.** At `r = √(3 + φ)` the element
"rotate the left disk by `-72°`, then the right disk by `-144°`" of `GG 5 5 r r` has infinite
order. -/
theorem orderOf_permB_sq_mul_permA :
    orderOf (permB 5 √(3 + φ) ^ 2 * permA 5 √(3 + φ)) = 0 := by
  have h := orderOf_wordPerm_low le_rfl (by
    have h0 : nsq (lineLow.B + lin lineLow.U (1, 0)) = (3, 1) := by decide
    rw [Real.sq_sqrt (by positivity)]
    have : leB (3, 1) (nsq (lineLow.B + lin lineLow.U (24, -14))) = true := by decide
    simpa [val] using val_le_of_leB this)
  simpa [wordPerm, sylPerm] using h

/-- At `r = √(3 + φ)` the element "`a`, then `b⁻¹`" of `GG 5 5 r r` has infinite order. -/
theorem orderOf_permB_inv_mul_permA :
    orderOf ((permB 5 √(3 + φ))⁻¹ * permA 5 √(3 + φ)) = 0 := by
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  have h0 : nsq (lineInv.B + lin lineInv.U (1, 0)) = (3, 1) := by decide
  have hrad : lineInv.radius (val (1, 0)) = √(3 + φ) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Line.radius; positivity),
      ← sq, lineInv.radius_val_sq, h0]
    simp [val, lineInv]
  have h := lineInv.orderOf_wordPerm one_ne_zero embed_pointE_ne_zero
    (by simp only [lineInv, val]; push_cast; linarith)
    (by simp only [lineInv, val]; push_cast; linarith) (by
      have : val lineInv.bwd / val lineInv.fwd = φ - 1 := by
        have h3 : (-2 + 2 * φ : ℝ) ≠ 0 := by linarith
        simp only [lineInv, val]
        push_cast
        rw [div_eq_iff h3]
        linear_combination (-2) * Real.goldenRatio_sq
      rw [this]
      exact_mod_cast Real.goldenRatio_irrational.sub_intCast 1)
    check_certInv check_certInv' le_rfl (by simp)
  have hb : permB 5 √(3 + φ) ^ 4 = (permB 5 √(3 + φ))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    ext1 z
    rw [← Equiv.Perm.iterate_eq_pow]
    exact congrFun (iterate_genB_self (n := 5) (by norm_num) _) z
  rw [hrad] at h
  simpa [lineInv, wordPerm, sylPerm, hb] using h

/-- **Elements of infinite order at every radius with an infinite group.** For every
`r ≥ √(3 + φ)` the group `GG 5 5 r r` contains an element of infinite order. -/
theorem exists_orderOf_eq_zero_five {r : ℝ} (hr : √(3 + φ) ≤ r) :
    ∃ g ∈ GG 5 5 r r, orderOf g = 0 := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have h1 := Real.goldenRatio_pos
  rcases le_total (r ^ 2) (val (nsq (lineLow.B + lin lineLow.U (24, -14)))) with h | h
  · exact ⟨_, wordPerm_mem_GG r _, orderOf_wordPerm_low hr h⟩
  rcases le_total (r ^ 2) (val (nsq (lineMid.B + lin lineMid.U (0, 0)))) with h' | h'
  · have hN : lineMid.N = 1 := rfl
    have h₀ : leB (nsq (lineMid.B + lin lineMid.U (4, -3)))
      (nsq (lineLow.B + lin lineLow.U (24, -14))) = true := by decide
    obtain ⟨c, hc₀, hc₁, rfl⟩ := lineMid.exists_radius_eq (c₀ := (4, -3)) (c₁ := (0, 0))
      (by decide) hr0 (by rw [hN]; simpa using (val_le_of_leB h₀).trans h)
      (by rw [hN]; simpa using h')
    refine ⟨_, wordPerm_mem_GG _ _, lineMid.orderOf_wordPerm one_ne_zero
      (embed_ne_zero_of_nsq (val_lt_of_leB (p := 0) (by decide) (by decide) |>.trans_eq' ?_))
      ?_ ?_ irrational_ratio_inv check_lineMid check_lineMid' hc₀ (by simpa using hc₁)⟩
    · simp
    · simpa [lineMid, val] using h1
    · simp [lineMid, val]
  · have hN : lineHigh.N = 1 := rfl
    have h₀ : leB (nsq (lineHigh.B + lin lineHigh.U (3, 3)))
      (nsq (lineMid.B + lin lineMid.U (0, 0))) = true := by decide
    have hU : embed lineHigh.U ≠ 0 := embed_ne_zero_of_nsq
      (val_lt_of_leB (p := 0) (by decide) (by decide) |>.trans_eq' (by simp))
    obtain ⟨c, hc₀, rfl⟩ := lineHigh.exists_radius_eq_of_le (c₀ := (3, 3)) one_ne_zero hU hr0
      (by rw [hN]; simpa using (val_le_of_leB h₀).trans h')
    refine ⟨_, wordPerm_mem_GG _ _, lineHigh.orderOf_wordPerm one_ne_zero hU ?_ ?_
      irrational_ratio check_lineHigh check_lineHigh' hc₀ (by simp)⟩
    · simp [lineHigh, val]
    · simpa [lineHigh, val] using h1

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

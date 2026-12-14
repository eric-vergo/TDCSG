/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenCostLower
public import TDCSG.Walls.GoldenCostNorm
public import TDCSG.Walls.GoldenCostSeed
public import TDCSG.Walls.GoldenCostUpper
public import TDCSG.Supercritical.Necklace

/-!
# The shortest word approaching a quarter

At and above the fivefold necklace radius the shortest word from zero
to the open ε-ball about a quarter has length between 1/(36ε) and
44√5/ε for 0 < ε ≤ 1/4. The same bounds already hold at the smaller
radius √(24 - 11φ). Only the upper bound needs a radius hypothesis.
-/

public section

open scoped goldenRatio Real
open TDCSG.Supercritical

namespace TDCSG.Five

private theorem quarter_le_halfWidth : 1 / 4 ≤ 3 * φ - 4 := by
  have h := nonneg_of_nonnegCheck (a := -8) (b := 5) (by decide)
  norm_num at h
  linarith

private theorem goldenCost_constant : 22 * goldenCostStep * φ ^ 3 = 44 * √5 := by
  rw [goldenCostStep, pow_succ φ 2, ← mul_assoc, mul_assoc 22, div_mul_cancel₀ _
    (pow_ne_zero _ Real.goldenRatio_ne_zero)]
  unfold Real.goldenRatio
  linear_combination -11 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

/-- Every pair in the same real interval admits a common word for all radii
above the seed certificate, with a uniform bound on the length. -/
theorem goldenCost_interval {x y : ℝ} (hx : |x| ≤ 3 * φ - 4) (hy : |y| ≤ 3 * φ - 4)
    {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 4) :
    ∃ w : List Letter, ε * w.length ≤ 44 * √5 ∧
      ∀ r ≥ √(24 - 11 * φ), dist (applyWord 5 r w x) (y : ℂ) < ε := by
  have ht : 1 / 4 ≤ goldenCostStep := by
    have h := nonneg_of_nonnegCheck (a := 13) (b := -8) (by decide)
    norm_num at h
    rw [goldenCostStep_eq]
    linarith
  have ha : goldenCostStep + goldenCostStep / φ = 2 * (3 * φ - 4) := by
    rw [goldenCostStep_div_eq, goldenCostStep_eq]
    ring
  rw [← goldenCost_constant]
  refine GoldenCost.interval (hε.trans_le (hs.trans ht)) ha (by norm_num) ?_ hx hy hε (hs.trans ht)
  intro p d hp hq hd
  obtain ⟨w, hw, he⟩ := goldenCost_seed_exact p d hp hq hd
  exact ⟨w, by exact_mod_cast hw, he⟩

/-- One word reaches the open ball about a quarter at every certified radius. -/
theorem goldenCost_upper {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 4) :
    ∃ w : List Letter, ε * w.length ≤ 44 * √5 ∧
      ∀ r ≥ √(24 - 11 * φ), dist (applyWord 5 r w 0) (1 / 4) < ε := by
  have hx : |(0 : ℝ)| ≤ 3 * φ - 4 := by rw [abs_zero]; linarith [quarter_le_halfWidth]
  have hy : |(1 / 4 : ℝ)| ≤ 3 * φ - 4 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact quarter_le_halfWidth
  simpa using goldenCost_interval hx hy hε hs

/-- The candidate lengths of signed physical disk words reaching the open target ball. -/
def quarterLengths (r ε : ℝ) : Set ℕ :=
  {m | ∃ w : List Letter, w.length = m ∧ dist (applyWord 5 r w 0) (1 / 4) < ε}

/-- Matching reciprocal bounds for the shortest physical word, including
the endpoint radius of the two seed certificates. -/
theorem goldenCost_bounds {r ε : ℝ} (hr : √(24 - 11 * φ) ≤ r) (hε : 0 < ε) (hs : ε ≤ 1 / 4) :
    ∃ m : ℕ, IsLeast (quarterLengths r ε) m ∧ 1 / 36 ≤ ε * m ∧ ε * m ≤ 44 * √5 := by
  obtain ⟨w, hw, he⟩ := goldenCost_upper hε hs
  have hm : w.length ∈ quarterLengths r ε := ⟨w, rfl, he r hr⟩
  have hl : IsLeast (quarterLengths r ε) (sInf (quarterLengths r ε)) :=
    ⟨Nat.sInf_mem ⟨_, hm⟩, fun _ h ↦ Nat.sInf_le h⟩
  refine ⟨_, hl, ?_, (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hl.2 hm)) hε.le).trans hw⟩
  obtain ⟨v, hv, hv'⟩ := hl.1
  rw [← hv]
  exact goldenCost_lower_of_lt hs hv'

/-- In particular, the same bounds hold from the fivefold necklace radius onward. -/
theorem goldenCost_necklace {r ε : ℝ} (hr : necklaceRadius 5 ≤ r) (hε : 0 < ε)
    (hs : ε ≤ 1 / 4) :
    ∃ m : ℕ, IsLeast (quarterLengths r ε) m ∧ 1 / 36 ≤ ε * m ∧ ε * m ≤ 44 * √5 := by
  refine goldenCost_bounds (le_trans ?_ hr) hε hs
  rw [necklaceRadius_five]
  have ht : √(24 - 11 * φ) ≤ 5 / 2 := by
    have h := nonneg_of_nonnegCheck (a := -71) (b := 44) (by decide)
    norm_num at h
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h : 5 / 4 < √(4 - √5) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  linarith

end TDCSG.Five

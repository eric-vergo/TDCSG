/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five.Cyclotomic

/-!
# Golden step words on a real segment

Two explicit words and their reflections realize the two seed displacements on the real
segment of half-width `3 * φ - 4`. The endpoint checks in the cyclotomic model certify
every turn at every point of each starting interval.
-/

@[expose] public section

open scoped Real goldenRatio

namespace TDCSG.Five

open Cyc

/-- The larger of the two seed displacements on the real segment. -/
noncomputable def goldenCostStep : ℝ := (5 - Real.sqrt 5) / φ ^ 2

/-- The larger seed displacement in the basis `1, φ`. -/
theorem goldenCostStep_eq : goldenCostStep = 14 - 8 * φ := by
  rw [goldenCostStep, div_eq_iff (pow_ne_zero 2 Real.goldenRatio_ne_zero), Real.goldenRatio_sq]
  have hs : √5 = 2 * φ - 1 := by unfold Real.goldenRatio; ring
  rw [hs]
  linear_combination 8 * Real.goldenRatio_sq

/-- The smaller seed displacement in the basis `1, φ`. -/
theorem goldenCostStep_div_eq : goldenCostStep / φ = 14 * φ - 22 := by
  rw [div_eq_iff Real.goldenRatio_ne_zero, goldenCostStep_eq]
  linear_combination -14 * Real.goldenRatio_sq

private def seedModel : Model := { pentagon with α := 24, β := -11 }

private theorem seedModel_isSound : seedModel.IsSound 5 where
  embed_rot := pentagon_isSound.embed_rot
  embed_rotInv := pentagon_isSound.embed_rotInv

private def realDirection : Cyc := ⟨1, 0, 0, 0⟩

private theorem embed_realDirection : embed realDirection = 1 := by
  simp [embed, realDirection]

private def longSeedWord : List Letter :=
  [.aInv, .bInv, .aInv, .bInv, .bInv, .aInv, .bInv, .aInv, .aInv, .bInv,
    .aInv, .bInv, .bInv, .aInv, .bInv, .aInv, .aInv, .bInv, .aInv, .bInv]

private def shortSeedWord : List Letter :=
  [.bInv, .aInv, .bInv, .bInv, .aInv, .bInv, .a, .b, .a, .bInv, .aInv,
    .bInv, .aInv, .b, .a, .b, .aInv, .bInv, .aInv, .aInv, .bInv, .aInv]

private def swapDisks : Letter → Letter
  | .a => .b
  | .aInv => .bInv
  | .b => .a
  | .bInv => .aInv

private theorem applyWord_real {w : List Letter} {p₀ q₀ p₁ q₁ p q : ℤ} {r t : ℝ}
    (hr : √(24 - 11 * φ) ≤ r)
    (hcheck : seedModel.wordCheck w (linePt realDirection p₀ q₀) (linePt realDirection p₁ q₁)
      (linePt realDirection (p₀ + p) (q₀ + q)) (linePt realDirection (p₁ + p) (q₁ + q)) = true)
    (hlt : (p₀ + q₀ * φ : ℝ) < p₁ + q₁ * φ)
    (ht : t ∈ Set.Icc (p₀ + q₀ * φ : ℝ) (p₁ + q₁ * φ)) :
    applyWord 5 r w (t : ℂ) = ((t + (p + q * φ) : ℝ) : ℂ) := by
  have hr' : √(seedModel.α + seedModel.β * φ) ≤ r := by
    simpa [seedModel, sub_eq_add_neg, neg_mul] using hr
  simpa only [embed_realDirection, mul_one] using
    seedModel_isSound.applyWord_linePt hr' hcheck hlt ht

private theorem seed_of_checks {w : List Letter} {p q : ℤ} {x d : ℝ}
    (hlen : w.length ≤ 22) (hstep : (p + q * φ : ℝ) < 2 * (3 * φ - 4))
    (hpos : seedModel.wordCheck w
      (linePt realDirection 4 (-3)) (linePt realDirection (-4 - p) (3 - q))
      (linePt realDirection (4 + p) (-3 + q))
      (linePt realDirection ((-4 - p) + p) ((3 - q) + q)) = true)
    (hneg : seedModel.wordCheck (w.map swapDisks)
      (linePt realDirection (4 + p) (-3 + q)) (linePt realDirection (-4) 3)
      (linePt realDirection ((4 + p) + -p) ((-3 + q) + -q))
      (linePt realDirection (-4 + -p) (3 + -q)) = true)
    (hx : |x| ≤ 3 * φ - 4) (hy : |x + d| ≤ 3 * φ - 4) (hd : |d| = (p + q * φ : ℝ)) :
    ∃ w : List Letter, w.length ≤ 22 ∧ ∀ r ≥ √(24 - 11 * φ),
      applyWord 5 r w x = ((x + d : ℝ) : ℂ) := by
  rcases abs_choice d with h | h
  · have hd' : d = (p + q * φ : ℝ) := h.symm.trans hd
    refine ⟨w, hlen, fun r hr ↦ ?_⟩
    rw [hd'] at hy ⊢
    exact applyWord_real hr hpos (by push_cast; linarith)
      ⟨by push_cast; linarith [(abs_le.mp hx).1],
        by push_cast; linarith [(abs_le.mp hy).2]⟩
  · have hd' : d = ((-p : ℤ) + (-q : ℤ) * φ : ℝ) := by
      push_cast
      linarith
    refine ⟨w.map swapDisks, by simpa using hlen, fun r hr ↦ ?_⟩
    rw [hd'] at hy ⊢
    exact applyWord_real hr hneg (by push_cast; linarith)
      ⟨by push_cast at hy ⊢; linarith [(abs_le.mp hy).1],
        by push_cast; linarith [(abs_le.mp hx).2]⟩

/-- Both seed steps, in either direction, are achieved by at most 22 turns when both
endpoints lie in the real segment of half-width `3 * φ - 4`. The same word works for every
radius at least `√(24 - 11 * φ)`. -/
theorem goldenCost_seed_exact (x d : ℝ) (hx : |x| ≤ 3 * φ - 4) (hy : |x + d| ≤ 3 * φ - 4)
    (hd : |d| = goldenCostStep ∨ |d| = goldenCostStep / φ) :
    ∃ w : List Letter, w.length ≤ 22 ∧ ∀ r ≥ √(24 - 11 * φ),
      applyWord 5 r w x = ((x + d : ℝ) : ℂ) := by
  have hφl := nonneg_of_nonnegCheck (a := -8) (b := 5) (by decide)
  have hφu := nonneg_of_nonnegCheck (a := 13) (b := -8) (by decide)
  norm_num at hφl hφu
  rcases hd with hd | hd
  · refine seed_of_checks (w := longSeedWord) (p := 14) (q := -8) (by decide)
      (by push_cast; linarith) (by decide) (by decide) hx hy ?_
    rw [hd, goldenCostStep_eq]
    push_cast
    ring
  · refine seed_of_checks (w := shortSeedWord) (p := -22) (q := 14) (by decide)
      (by push_cast; linarith) (by decide) (by decide) hx hy ?_
    rw [hd, goldenCostStep_div_eq]
    push_cast
    ring

/-- Both seed displacements are realized by a word of at most 22 letters, uniformly for
all radii at least `5 / 2`. -/
theorem goldenCost_seed (x d : ℝ) (hx : |x| ≤ 3 * φ - 4) (hy : |x + d| ≤ 3 * φ - 4)
    (hd : |d| = goldenCostStep ∨ |d| = goldenCostStep / φ) :
    ∃ w : List Letter, w.length ≤ 22 ∧ ∀ r ≥ (5 / 2 : ℝ),
      applyWord 5 r w x = ((x + d : ℝ) : ℂ) := by
  have hrad : √(24 - 11 * φ) ≤ (5 / 2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · have hφ := nonneg_of_nonnegCheck (a := -21) (b := 13) (by decide)
      norm_num at hφ
      linarith
  obtain ⟨w, hw, heq⟩ := goldenCost_seed_exact x d hx hy hd
  exact ⟨w, hw, fun r hr ↦ heq r (hrad.trans hr)⟩

end TDCSG.Five

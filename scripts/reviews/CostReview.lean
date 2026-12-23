/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks for row queries, mask bounds and switching costs -/

namespace TDCSG.CostReview

open Walls.AdaptiveRow Walls.OrbitRow Supercritical

/-- Erase an arbitrary installed list. Its replacement can attain both minima at the
necklace radius, even though all entries of the original list are unavailable. -/
theorem replacement (u : Fin 6 → ℂ) :
    let r := necklaceRadius 5
    let E := Set.range u
    Budget r 11 (width r 11) E 6 4 ∧
      ¬ Fixed r 11 (width r 11) E 5 ∧ ¬ Adaptive r 11 (width r 11) E 3 ∧
      ¬ (∀ j, u j ∉ E) := by
  have hE := not_relativelyDense_of_bounded (Set.finite_range u).isBounded
  dsimp only
  rw [budget_iff le_rfl (by decide) hE, fixed_iff le_rfl (by decide) hE,
    adaptive_iff le_rfl (by decide) hE]
  exact ⟨by decide, by decide, by decide, fun h ↦ h 0 (Set.mem_range_self _)⟩

/-- A crop chosen before the erasure can lose every possible query. -/
theorem outside_crop (B : ℝ) :
    let r := necklaceRadius 5
    ∃ E : Set ℂ, ¬ Five.RelativelyDense E ∧ Budget r 11 (width r 11) E 6 4 ∧
      ∀ z ∉ E, B < ‖z‖ := by
  have hE := not_relativelyDense_of_bounded (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := B))
  refine ⟨_, hE, (budget_iff le_rfl (by decide) hE).mpr (by decide), fun z hz ↦ ?_⟩
  simpa using hz

open Walls.MaskEqual

/-- The same finite input tests a failed linear estimate and a valid cubic estimate. -/
theorem residual :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ 1 + ω + ω ^ 2 = 0 ∧ ∀ K : ℝ, 0 < K →
      ∃ (c : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ (Function.support c).Finite ∧ (∑' z, ‖c z‖) ≤ 1 ∧
        (∀ z, ‖c z + ω * c (z - 1) + ω ^ 2 * c (z - 3)‖ ≤ ε) ∧
        K * ε < ‖c 0‖ ∧ ‖c 0‖ ^ 3 ≤ 2 * ε := by
  obtain ⟨ω, hω, hsum, h⟩ := equal_lower
  refine ⟨ω, hω, hsum, fun K hK ↦ ?_⟩
  obtain ⟨c, ε, hf, hc, hm, he, hl⟩ := h K hK
  have hb : ‖c 0‖ ^ 3 ≤ 2 * ε := by
    have hb := off_progression (a := 0) (b := 1) (d := 3) (u := 1) (v := ω) (w := ω ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [hω]) (by simp [norm_pow, hω]) hc hm (by simpa using he) 0
    simpa using hb
  refine ⟨c, ε, ?_, hf, hm, he, hl, hb⟩
  have hε := (norm_nonneg _).trans (he 0)
  have hp := (mul_nonneg hK.le hε).trans_lt hl
  linarith [pow_pos hp 3]

/-- With all positions equal the same phases kill a unit mass exactly. -/
theorem coincidence :
    ∃ (ω : ℂ) (c : ℂ → ℂ), ‖ω‖ = 1 ∧ Summable c ∧ (∑' z, ‖c z‖) = 1 ∧
      (∀ z, c z + ω * c z + ω ^ 2 * c z = 0) ∧ ‖c 0‖ = 1 := by
  obtain ⟨ω, hn, hω, -⟩ := equal_lower
  let c (z : ℂ) := if z = 0 then (1 : ℂ) else 0
  refine ⟨ω, c, hn, summable_of_ne_finset_zero (s := {0}) (by simp [c]),
    by simp [c, apply_ite norm], fun z ↦ ?_, by simp [c]⟩
  linear_combination c z * hω

#print axioms replacement
#print axioms outside_crop
#print axioms residual
#print axioms coincidence
#print axioms exact_costs
#print axioms pair_transfer
#print axioms dominant
#print axioms dominant_attained
#print axioms equal_bound

end TDCSG.CostReview

namespace TDCSG.CostReview

open Smoothing Smoothing.SwitchGrowth

open scoped Real

/-- The global one-letter factor in the logarithmic lower bound. -/
theorem gain_value : SharedCost.gain left right = 1 + π / 2 + 1 / 4 := by
  simp only [SharedCost.gain, left, right, profile, SharedCost.Profile.shear,
    Nat.cast_ofNat, Real.sq_sqrt (by norm_num : 0 ≤ (1 : ℝ) / 2), abs_of_pos Real.pi_pos,
    max_self]
  field_simp
  ring

/-- Two blocks applied to the first basis vector test the order and signs of the shears. -/
theorem tangent :
    let v := fderiv ℝ (forwardWord left.turn right.turn (word 2)) p p
    xCoord v = 5 ∧ yCoord v = 3 := by
  have h : HasFDerivAt step derivative (step p) := by simpa using hasFDerivAt_step
  have he : forwardWord left.turn right.turn (word 2) = step ∘ step :=
    funext fun z ↦ forwardWord_word 2 z
  dsimp only
  rw [he, (h.comp p hasFDerivAt_step).fderiv, ContinuousLinearMap.comp_apply,
    (derivative_coords (derivative p)).1, (derivative_coords (derivative p)).2,
    (derivative_coords p).1, (derivative_coords p).2]
  norm_num [xCoord, yCoord, p]

/-- One switched word beats every pure run of equal or smaller length on the same pair. -/
theorem beats (η : ℝ) (hη : 0 < η) :
    ∃ ε > (0 : ℝ), 0 < dist (seed ε) p ∧ dist (seed ε) p < η ∧
      ∀ (d : Bool) (j : ℕ), j ≤ (word 16).length →
        dist (forwardWord left.turn right.turn (List.replicate j d) (seed ε))
          (forwardWord left.turn right.turn (List.replicate j d) p) <
        dist (forwardWord left.turn right.turn (word 16) (seed ε))
          (forwardWord left.turn right.turn (word 16) p) := by
  obtain ⟨ε, hε, hd, hη', hm⟩ := exists_expansion 16 hη
  refine ⟨ε, hε, hd, hη', fun d j hj ↦ ?_⟩
  rw [forwardWord_word_fix]
  apply (pure_bound d j (seed ε) p).trans_lt
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hd) hm
  rw [length_word] at hj
  have hj' : (j : ℝ) ≤ 128 := by exact_mod_cast hj
  calc
    _ ≤ 1 + (128 : ℝ) * (4 / 2 + 1 / 4) := by gcongr; exact Real.pi_lt_four.le
    _ < _ := by norm_num

#print axioms tangent
#print axioms gain_value
#print axioms beats
#print axioms exists_logarithmic_escape
#print axioms log_length_le_of_separation
#print axioms pure_length_le_of_separation

end TDCSG.CostReview

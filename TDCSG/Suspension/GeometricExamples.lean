/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Geometric
public import TDCSG.CriticalRadius.Statements

/-!
# Strict irrational rotations above the two even-order critical radii

The orders eight and twelve admit arbitrarily short rotation charts based at their
critical points, with respective rotation numbers `1 / √2` and `1 / (3 - √3)`.
The words in each pair are strict on a common ball of half the radius increase.
-/

@[expose] public section

namespace TDCSG.Suspension

open Continuation CriticalRadius Metric
open scoped Real

variable {s δ : ℝ}

private theorem orbit_form {n m : ℕ} {r c ε : ℝ} {p v : ℂ}
    (h : ∀ k : ℕ, p + ((c * ε ^ (k + m) : ℝ) : ℂ) * v ∈ orbit n n r r p) (k : ℕ) :
    p + (ε ^ k) • (((c * ε ^ m : ℝ) : ℂ) * v) ∈ orbit n n r r p := by
  convert h k using 2
  rw [Complex.real_smul, pow_add]
  push_cast
  ring

/-- Order eight, at each radius strictly above the critical one. -/
theorem eight_strictRotation (hs : criticalRadius 8 < s) (hδ : 0 < δ) :
    ∃ C : StrictRotation 8 s Eight.pStar (1 / √2), ‖C.span‖ < δ ∧
      ∀ z ∈ closedBall Eight.pStar ((s - criticalRadius 8) / 2),
        wordCost 8 C.advance z < s ∧ wordCost 8 C.wrap z < s := by
  have h : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h' : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have he : √2 - 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hi : Irrational (√2 - 1) := by simpa using irrational_sqrt_two.sub_natCast 1
  have hv : ((4 * (√2 - 1) ^ 1 : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by have := he.1; positivity)) Complex.I_ne_zero
  rw [criticalRadius_eight] at hs ⊢
  have H := geometric_rotation (by decide) (Real.sqrt_nonneg _) hs he hi hv
    (orbit_form (mem_orbit_pStar_eight_pow le_rfl)) hδ
  rw [show 1 + (√2 - 1) = √2 by ring] at H
  exact H

/-- Order twelve, at each radius strictly above the critical one. -/
theorem twelve_strictRotation (hs : criticalRadius 12 < s) (hδ : 0 < δ) :
    ∃ C : StrictRotation 12 s Twelve.pStar (1 / (3 - √3)), ‖C.span‖ < δ ∧
      ∀ z ∈ closedBall Twelve.pStar ((s - criticalRadius 12) / 2),
        wordCost 12 C.advance z < s ∧ wordCost 12 C.wrap z < s := by
  have h : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have he : 2 - √3 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hi : Irrational (2 - √3) := by simpa using Nat.prime_three.irrational_sqrt.natCast_sub 2
  have hv' : Twelve.chordDir ≠ 0 := fun h₀ => by
    have := congrArg Complex.im h₀
    simp [Twelve.chordDir] at this
  have hv : ((2 * (2 - √3) ^ 2 : ℝ) : ℂ) * Twelve.chordDir ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by have := he.1; positivity)) hv'
  rw [criticalRadius_twelve] at hs ⊢
  have H :=
    geometric_rotation (by decide) (Real.sqrt_nonneg _) hs he hi hv
      (orbit_form (mem_orbit_pStar_twelve_pow le_rfl)) hδ
  rw [show 1 + (2 - √3) = 3 - √3 by ring] at H
  exact H

end TDCSG.Suspension

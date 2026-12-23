/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.MaskThree
import TDCSG.Walls.MaskThreeSharp

open TDCSG.Walls.MaskThree

-- The dominant magnitude is attained at equality on three noncollinear positions.
example {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖(2 * Complex.I) * c z - c (z - 1) + Complex.I * c (z - Complex.I)‖ ≤ ε)
    (x : ℂ) : 2 * ‖c x‖ ^ 3 ≤ 4802 * ε * M ^ 2 := by
  have h : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [← h]
  refine dominant (a := 0) (b := 1) (d := Complex.I) (v := -1) (w := Complex.I)
    (by norm_num) (Ne.symm Complex.I_ne_zero) hc hm ?_ (fun z ↦ ?_) x
  · rw [h]
    norm_num [Complex.norm_I]
  · simpa only [sub_eq_add_neg, neg_zero, add_zero, neg_mul, one_mul] using he z

-- Subordinate weights can vanish, including when their positions coincide.
example {c : ℂ → ℂ} (hc : Summable c) {M ε : ℝ} (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖c z‖ ≤ ε) (x : ℂ) : ‖c x‖ ^ 3 ≤ 4802 * ε * M ^ 2 := by
  have h := dominant (a := 0) (b := 1) (d := 1) (u := 1) (v := 0) (w := 0) (by norm_num)
    (by norm_num) hc hm (by simp) (fun z ↦ by simpa using he z) x
  simpa only [norm_one, one_mul] using h

-- A collision with the dominant tap can cancel the reading of a nonzero finite signal.
example : ∃ c : ℂ → ℂ, Summable c ∧ c 0 ≠ 0 ∧
    ∀ z, 1 * c (z - 0) + (-1) * c (z - 0) + 0 * c (z - 1) = 0 := by
  let c (z : ℂ) : ℂ := if z = 0 then 1 else 0
  refine ⟨c, summable_of_ne_finset_zero (s := {0}) (fun z hz ↦ ?_), by simp [c], by simp⟩
  simpa only [c, Finset.mem_singleton, ite_eq_right_iff, one_ne_zero, imp_false] using hz

-- The concrete unevenly spaced mask has a finite-support counterexample at exponent two.
example (K : ℝ) (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖2 * c z - 3 * c (z - 1) + c (z - 3)‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ 2 :=
  skipped_lower (by decide) hK

#print axioms TDCSG.Walls.MaskThree.binomialWeight_mul_sqrt_le
#print axioms TDCSG.Walls.MaskThree.walk_bound
#print axioms TDCSG.Walls.MaskThree.dominant
#print axioms TDCSG.Walls.MaskThree.dominant_bound
#print axioms TDCSG.Walls.MaskThree.skipped_lower
#print axioms TDCSG.Walls.MaskThree.strict_triangle_skipped_lower

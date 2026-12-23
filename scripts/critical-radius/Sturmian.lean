/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.Sturmian

/-!
# Downstream checks for raw Sturmian turns

Run `lake env lean scripts/critical-radius/Sturmian.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.CriticalRadius.Sturmian
open TDCSG.Physics.Fibonacci TDCSG.Suspension

namespace SturmianChecks

-- Existence of an actual mixed ray, excluding every lower irrational mechanical coding.
example : ∃ (p : ℂ) (R : ActiveFrameRay 7 14 p (firstRadius 7 14)),
    ∀ a x : ℝ, Irrational a → 0 < a → a < 1 → ¬ ∀ i, R.center i = center (bit a x i) := by
  obtain ⟨p, ⟨R⟩⟩ := exists_activeFrameRay_firstRadius
    (show Admissible 7 14 by unfold Admissible; decide)
  exact ⟨p, R, fun _ x hi hp ho ↦ no_ray (by decide) (by decide) R hi hp ho x⟩

-- Fibonacci return lengths can occur as returns at five but not as raw centers at seven.
example {p : ℂ} {r : ℝ} (R : ActiveFrameRay 7 7 p r) :
    ¬ ∀ i, R.center i = center (record alpha i) :=
  (flippable_record ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩).no_ray (by decide) (by decide) R

example (n : ℕ) :
    WordValid 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase alpha) n)
      (fiveChord.point (fiveChord.phase alpha)) (fiveChord.point (fiveChord.phase alpha)) :=
  path_valid ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩ n

-- Test the upper convention on its seam, with the opposite label assignment.
example {p : ℂ} {r : ℝ} (R : ActiveFrameRay 2 7 p r) :
    ¬ ∀ i : ℕ, R.center i = center
      (!(decide (⌈(0 : ℝ) + ↑(i + 1 : ℕ) * alpha⌉ - ⌈(0 : ℝ) + i * alpha⌉ = 1))) :=
  (flippable_upper alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 0).complement.no_ray
    (by decide) (by decide) R

-- The real translation control really has a bounded path at the Fibonacci slope.
example : ∃ z : ℕ → ℝ, (∀ i, z i ∈ Set.Ico (0 : ℝ) 1) ∧
    ∀ i, z (i + 1) = z i + if bit alpha alpha i then alpha - 1 else alpha :=
  translation_walk alpha_mem_Ioo.1 alpha_mem_Ioo.2 alpha

-- Check the nontrivial powers 6 mod 7 and 3 mod 14 without assuming injectivity.
private def orders (b : Bool) : ℕ := if b then 14 else 7
private def powers (b : Bool) : ℕ := if b then 3 else 6

example {r : ℝ} (z : ℕ → ℂ)
    (step : ∀ i, z (i + 1) =
      turn (fun b ↦ Letter.factor (orders b) .a ^ powers b) (bit alpha 0 i) (z i))
    (bound : ∀ i, ‖z i‖ ≤ r) : False :=
  (flippable_bit alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 0).no_powers
    orders powers (by decide) (by decide) z step (c := fun _ ↦ 0) (r := r) (by simpa)

-- A single interchange 1101 versus 1011 has a common initial and final 1.
private def sample (k : ℕ) : Bool := decide (k ≠ 1 ∧ k ≠ 4)

private theorem flip : Flip sample 0 1 2 0 1 3 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · intro k hk
    obtain rfl : k = 0 := by omega
    decide
  · intro k hk h₁ h₂
    interval_cases k <;> first | contradiction | decide

-- The opposite half turns are separated by eight, so the squared cost is at least four.
example {B : ℝ} {c : Bool → ℂ}
    (hx : Fits (turn (fun _ ↦ -1)) c B sample 2 4)
    (hy : Fits (turn (fun _ ↦ -1)) c B sample 0 4) : 4 ≤ B := by
  have T := FlipTree.branch flip (.leaf hx) (.leaf hy)
  have hi (b) : Isometry (turn (fun _ ↦ -1) b) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg (x - y)]
    congr 1
    unfold turn
    ring
  have hsep : Separated (turn (fun _ ↦ -1)) 8 := by
    intro z
    rw [gap]
    norm_num
  have H := T.bound one_pos hi (by norm_num : (0 : ℝ) < 8) hsep
  norm_num at H
  exact H

#print axioms Flip.save
#print axioms FlipTree.bound
#print axioms Flippable.unbounded
#print axioms Flippable.no_walk
#print axioms flippable_bit
#print axioms flippable_upper
#print axioms translation_walk
#print axioms Flippable.commute
#print axioms Flippable.words
#print axioms gap
#print axioms Flippable.no_turns
#print axioms Flippable.no_powers
#print axioms Flippable.no_ray
#print axioms no_ray
#print axioms flippable_record

end SturmianChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import TDCSG.Basic

/-!
# Switch walks with dense centres or with finite height differences
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- A switch walk starting at the physical centre `c` whose pulled-back centres with
label `c` accumulate on the disk of radius `s - r` about `c` in every tail. -/
@[expose] def HasDiskDenseSwitchWalk (n : ℕ) (r s : ℝ) (p c : ℂ) : Prop :=
  ∃ a d : ℕ → ℂ, a 0 = c ∧ d 0 = c ∧
    (∀ i, d i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) < s) ∧
    (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = d (i + 1) - d i) ∧
    ∀ m : ℕ, closedBall c (s - r) ⊆ closure (a '' {i | m ≤ i ∧ d i = c})

/-- A normalized switch walk visiting infinitely many parallel lines in each unit
direction. The lines are specified by the transverse heights of the centres. -/
@[expose] def HasInfiniteSwitchHeights (n : ℕ) (t : ℝ) (p : ℂ) : Prop :=
  ∃ a c : ℕ → ℂ, a 0 = c 0 ∧
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ t) ∧
    (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    ∀ V : ℂ, ‖V‖ = 1 → (range fun i ↦ ((a i - p) / V).im).Infinite

/-- Common finite sets of algebraic directions and height differences for all
switch walks with infinitely many distinct centres at radii at most `t`. -/
@[expose] def HasUniformSwitchHeights (n : ℕ) (t : ℝ) : Prop :=
  ∃ (D : Set ℂ) (H : Set ℝ), D.Finite ∧ H.Finite ∧
    (∀ V ∈ D, ‖V‖ = 1 ∧ IsAlgebraic ℚ V) ∧ (∀ b ∈ H, IsAlgebraic ℚ b) ∧
    ∀ {p : ℂ} {a c : ℕ → ℂ}, (range a).Infinite →
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) → (∀ i, dist p (a i) ≤ t) →
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) →
      ∃ V ∈ D, ∀ i j, ((a i - a j) / V).im ∈ H

end TDCSG.CriticalRadius

end

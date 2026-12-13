/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Basic

/-!
# Switch walks in prescribed cosets

Fix both the subgroup and the finite set of representatives. The phase can vary with
the radius, and the walk must visit infinitely many distinct pulled-back centres.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- The radii admitting an infinite-range switch walk in the cosets of `H` represented by `A`. -/
def cosetWalkRadii (n : ℕ) (A : Finset ℂ) (H : AddSubgroup ℂ) : Set ℝ :=
  {r | ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
    (∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ)) ∧
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i, dist p (a i) ≤ r) ∧
    ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i}

end TDCSG.CriticalRadius

end

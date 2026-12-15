/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Polynomial sums along an orbit of the power map
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Filter Polynomial

/-- The remainder after removing the first `j` samples from a proposed sum `y`. -/
def trail (b : ℕ) (r : ℚ[X]) (x y : ℝ) (j : ℕ) : ℝ :=
  y - ∑ i ∈ Finset.range j, aeval (x ^ b ^ i) r

/-- The bivariate relation holds at every sufficiently late pair of point and remainder. -/
def zeroTail (b : ℕ) (r : ℚ[X]) (x y : ℝ) (P : (ℚ[X])[X]) : Prop :=
  ∀ᶠ j : ℕ in atTop, P.eval₂ (aeval (x ^ b ^ j)).toRingHom (trail b r x y j) = 0

/-- The sum of the first `L` samples as a polynomial in the starting point. -/
def partialSum (b : ℕ) (r : ℚ[X]) (L : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range L, r.comp (X ^ b ^ i)

end TDCSG.Continuation.Mahler

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic
import TDCSG.CriticalRadius.RadiusLens

/-!
# No return to the open lens at small radii

Two rays from a disk center to points in the open lens cannot differ by a
nontrivial power of the turn at or below the secant bound.
-/

public section

open Complex Metric TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {x c d u : ℂ} {r : ℝ}

/-- A nonidentity turn cannot take a point in the open overlap to another point there. -/
theorem notMem_ball_of_lens_turn (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹)
    (hcd : dist d c = 2) (hu : u ^ n = 1) (hne : u ≠ 1)
    (hx : x ∈ ball c r) (hy : x ∈ ball d r) : c + u * (x - c) ∉ ball d r := by
  intro hz
  have he := dist_eq_of_lens_return hn hr hcd hu hne
    (ball_subset_closedBall hx) (ball_subset_closedBall hy) (ball_subset_closedBall hz)
  exact (mem_ball.mp hx).ne he.1

end TDCSG.Continuation

end

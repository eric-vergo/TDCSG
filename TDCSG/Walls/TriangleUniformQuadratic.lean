/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformSlope

/-!
# A uniform quadratic estimate at fixed displacements
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

/-- One constant for all complex taps at a fixed pair of displacements. -/
def Quadratic (p q : ℂ) (K : ℝ) : Prop :=
  ∀ (u v w : ℂ) {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
    (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
    ∀ x, (‖u‖ + ‖v‖ + ‖w‖) * ‖f x‖ ^ 2 ≤ K * M * ε
end TDCSG.Walls.TriangleUniform

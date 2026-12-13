/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTileConverse
public import TDCSG.Family.WordCubeThreshold

/-!
# Endpoints of frames with prescribed linear part
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Family

/-- Endpoints at `x` of valid words whose global affine maps have linear part `α`. -/
def frameEndpoints (n : ℕ) (s : ℝ) (x α : ℂ) : Set ℂ :=
  {y | ∃ w : List Letter, WordValid n s w x x ∧ ∀ z : ℂ, globalWord n w z = α * (z - x) + y}

/-- A seed admits arbitrarily small pairs of linearly independent frame shifts. -/
def HasSmallFrameBasis (n : ℕ) (R : ℝ) (x : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u v : ℂ, FrameShift n R x u ∧ FrameShift n R x v ∧
    ‖u‖ + ‖v‖ < ε ∧ determinant u v ≠ 0

end TDCSG.Family

end

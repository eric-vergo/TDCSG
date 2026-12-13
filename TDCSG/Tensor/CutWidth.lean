/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar mean width

The normalization gives a segment its Euclidean length.
-/

@[expose] public section

open Real MeasureTheory

namespace TDCSG.Tensor

noncomputable section

/-- Signed distance along the axis at angle `t`. -/
def proj (t : ℝ) (z : ℂ) : ℝ := z.re * cos t + z.im * sin t

/-- Length of the projected span. -/
def width (s : Finset ℂ) (t : ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h (proj t) - s.inf' h (proj t) else 0

/-- Half the integral of projected span over unoriented axes. -/
def delta (s : Finset ℂ) : ℝ := (∫ t in (0 : ℝ)..π, width s t) / 2

end

end TDCSG.Tensor

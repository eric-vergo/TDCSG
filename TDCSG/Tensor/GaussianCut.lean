/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Cut

/-!
# Gaussian threshold cuts of placed tensors

In complex coordinates the standard planar Gaussian has density
`exp (-‖g‖² / 2) / (2π)` against area.
-/

@[expose] public section

open Real MeasureTheory

namespace TDCSG.Tensor

noncomputable section

variable {F R : Type*} {D : F → Type*}

/-- The upper side of the cut normal to a possibly nonunit vector. -/
def gaussianAbove (z : F → ℂ) (g : ℂ) (h : ℝ) : Set F :=
  {x | h < (z x).re * g.re + (z x).im * g.im}

/-- Density against Lebesgue area in complex coordinates. -/
def gaussianDensity (g : ℂ) : ℝ := exp (-‖g‖ ^ 2 / 2) / (2 * π)

variable [Fintype F] [Field R] [∀ x, Fintype (D x)]

/-- The Gaussian integral with the normalization that gives a binary wire
its Euclidean length. -/
def gaussianCut (z : F → ℂ) (T : (∀ x, D x) → R) : ℝ :=
  √(2 * π) / 2 * ∫ g : ℂ, gaussianDensity g * ∫ h, logRank T (gaussianAbove z g h)

/-- Target statement for the change from Gaussian vectors to unoriented axes. -/
def GaussianFormula (z : F → ℂ) (T : (∀ x, D x) → R) : Prop :=
  (∀ g, Integrable (fun h ↦ logRank T (gaussianAbove z g h))) ∧
  Integrable (fun g ↦ gaussianDensity g * ∫ h, logRank T (gaussianAbove z g h)) ∧
  gaussianCut z T = cutValue z T

end

end TDCSG.Tensor

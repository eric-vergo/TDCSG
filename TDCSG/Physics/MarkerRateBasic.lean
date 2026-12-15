/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.OrbitAttainmentFlags
public import TDCSG.Physics.SingleSwapExamples
import Mathlib.Tactic

/-! # Entanglement infidelity with a pure route marker -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss LossCirculation

variable {Z I X Y D : Type*} [Fintype Z] [Fintype I] [Fintype X] [Fintype Y]
  [Fintype D] [DecidableEq Y]

/-- The smaller route probability. -/
def pMin (a : Bool → ℂ) : ℝ := min (‖a false‖ ^ 2) (‖a true‖ ^ 2)

/-- Absolute overlap of the two marker vectors. -/
def overlap (v : Bool → Z → ℂ) : ℝ := ‖∑ z, conj (v false z) * v true z‖

/-- The composite Kraus matrices of the joint decoder on one erased sector.
The route probability is factored out. -/
def blocks (d : D → Matrix I (Z × Y) ℂ) (u : Z → ℂ) (B : Matrix Y I ℂ)
    (i : D) : Matrix I I ℂ := d i * tag Y u * B

/-- Entanglement infidelity on the maximally mixed input, from the squared
traces of the composites in `PairedLoss.FlagExact` for a single isometric encoder. -/
def infidelity (lost : Bool → X → Bool) (kept : Bool → X → Y) (a : Bool → ℂ)
    (v : Bool → Z → ℂ) (A : Matrix X I ℂ) (d : D → Matrix I (Z × Y) ℂ) : ℝ :=
  1 - (∑ r, ‖a r‖ ^ 2 * ∑ b, ∑ i,
    ‖(blocks d (v r) (lossBranch (lost r) (kept r) b * A) i).trace‖ ^ 2) /
    (Fintype.card I : ℝ) ^ 2

theorem prob_sum (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ‖a true‖ ^ 2 + ‖a false‖ ^ 2 = 1 := by
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Fintype.sum_bool,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    congrArg Complex.re ha

end TDCSG.Physics.MarkerRate

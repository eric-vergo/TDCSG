/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateLower
public import TDCSG.Physics.MarkerRateUpper
import Mathlib.Tactic

/-! # Quadratic infidelity bounds at logical dimension ten -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss.Examples

universe u

variable {Z : Type u} [Fintype Z] [DecidableEq Z]

/-- All attainable entanglement infidelities on the reflected table, over
isometries and complete finite decoders on the joint marker and packed register. -/
def errors (a : Bool → ℂ) (v : Bool → Z → ℂ) : Set ℝ :=
  {x | ∃ A : Matrix (Fin 27) (Fin 10) ℂ, Aᴴ * A = 1 ∧
    ∃ (D : Type u) (_ : Fintype D) (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ),
      (∑ i, (d i)ᴴ * d i = 1) ∧ x = infidelity lost kept a v A d}

variable (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
  (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)

include ha hv

theorem upper_mem : 9 / 50 * (pMin a * overlap v ^ 2) ∈ errors a v := by
  obtain ⟨d, hd, he⟩ := upper a ha v hv
  exact ⟨encoder, encoder_isometry, _, inferInstance, d, hd, he.symm⟩

/-- Uniform quadratic bounds, including orthogonal and coincident markers
and allowing either route probability to be zero. -/
theorem bounds :
    pMin a * overlap v ^ 2 / 14400 ≤ sInf (errors a v) ∧
      sInf (errors a v) ≤ 9 / 50 * (pMin a * overlap v ^ 2) := by
  have lo : ∀ x ∈ errors a v, pMin a * overlap v ^ 2 / 14400 ≤ x := by
    rintro _ ⟨A, hA, D, _, d, hd, rfl⟩
    exact lower a ha v hv A hA d hd
  have hi := upper_mem a ha v hv
  exact ⟨le_csInf ⟨_, hi⟩ lo, csInf_le ⟨_, fun _ hx ↦ lo _ hx⟩ hi⟩

/-- With both routes present, arbitrarily accurate recovery is possible
exactly when the two pure markers are orthogonal. -/
theorem zero_iff (present : ∀ r, a r ≠ 0) :
    sInf (errors a v) = 0 ↔ ∑ z, conj (v false z) * v true z = 0 := by
  obtain ⟨lo, hi⟩ := bounds a ha v hv
  constructor
  · intro h
    by_contra hn
    have hp : 0 < pMin a := lt_min (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (present false)))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (present true)))
    have hh : 0 < overlap v := norm_pos_iff.mpr hn
    exact (show 0 < pMin a * overlap v ^ 2 / 14400 by positivity).not_ge (lo.trans_eq h)
  · intro h
    exact le_antisymm (by simpa [overlap, h] using hi) (by simpa [overlap, h] using lo)

end TDCSG.Physics.MarkerRate

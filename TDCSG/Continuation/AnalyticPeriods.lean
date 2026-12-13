/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic

/-!
# Translation rules on a disk

The seed translation is the right turn followed by the inverse left turn.
Rotation is by an inverse left turn, and sums may be formed whenever three
successive points fit strictly inside the left disk.
-/

@[expose] public section

open Metric

namespace TDCSG.Continuation

/-- Rules for a translation identity on the whole overlap of the left disk with
its translate. -/
structure Periods (n : ℕ) (r : ℝ) (P : ℂ → Prop) : Prop where
  seed : P (2 * ((Letter.factor n .a)⁻¹ - 1))
  rotate : ∀ s, P s → P ((Letter.factor n .a)⁻¹ * s)
  neg : ∀ s, P s → P (-s)
  add : ∀ x s t, x ∈ ball leftCenter r → x + s ∈ ball leftCenter r →
    x + s + t ∈ ball leftCenter r → P s → P t → P (s + t)

end TDCSG.Continuation

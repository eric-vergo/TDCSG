/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Finite references for a countable logical alphabet

The logical basis is indexed by the natural numbers. The environment keeps the
erased physical label and an arbitrary Hilbert space of further degrees of freedom.
-/

@[expose] public section

open scoped lp

namespace TDCSG.InfiniteErasure

/-- A probability distribution on finitely many logical basis labels.
Only the weights on the indicated support are used. -/
structure Reference where
  support : Finset ℕ
  weight : ℕ → ℝ
  nonneg : ∀ j ∈ support, 0 ≤ weight j
  sum_one : ∑ j ∈ support, weight j = 1

variable {N : ℕ} {Label H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Entanglement fidelity for the reference with Schmidt weights `p`, given the
environment amplitudes after projecting the decoded output onto each input label. -/
noncomputable def fidelity (v : ℕ → ℓ²(Label, H)) (p : Reference) : ℝ :=
  ‖∑ j ∈ p.support, p.weight j • v j‖ ^ 2

/-- For each lost position and logical input, projection onto the correct logical
label cannot increase the probability mass at any value of the erased register. -/
def FiberBound (e : ℕ → ℓ²(Fin N → Label, ℂ)) (v : Fin N → ℕ → ℓ²(Label, H)) : Prop :=
  ∀ i j a, ‖v i j a‖ ^ 2 ≤ ∑' x : {x : Fin N → Label // x i = a}, ‖e j x.val‖ ^ 2

end TDCSG.InfiniteErasure

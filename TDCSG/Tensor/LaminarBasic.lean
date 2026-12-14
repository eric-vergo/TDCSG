/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SharedRestriction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Simultaneous recovery on disjoint or nested cuts
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar

open WithLp
open scoped InnerProductSpace

noncomputable section

variable {F J C : Type*} [Fintype F] {D : F → Type*} [∀ x, Fintype (D x)]

/-- Every pair of oriented cuts is nested or disjoint. Repetitions are allowed. -/
def Compatible (S : C → Set F) : Prop :=
  ∀ a b, S a ⊆ S b ∨ S b ⊆ S a ∨ Disjoint (S a) (S b)

open Classical in
/-- Squared Frobenius norm of a coefficient array. -/
def mass (Y : (∀ x, D x) → ℂ) : ℝ := ∑ x, ‖Y x‖ ^ 2

open Classical in
/-- Upper bound on the unnormalized reduced density, tested on unit vectors. -/
def Marginal (Y : (∀ x, D x) → ℂ) (U : Set F) (b : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ (∀ x : U, D x), ‖v‖ = 1 →
    ∑ y, ‖⟪v, toLp 2 ((flatten Y U).col y)⟫_ℂ‖ ^ 2 ≤ b

open Classical in
/-- Each term pays only at its own chosen cut. -/
def AssignedBound (Y : (∀ x, D x) → ℂ) (T : J → (∀ x, D x) → ℂ)
    (S : J → Set F) (b : J → ℝ) (s : Finset J) : Prop :=
  mass Y ≤ mass (Y - ∑ j ∈ s, T j) + ∑ j ∈ s, (flatten (T j) (S j)).rank * b j

open Classical in
/-- One and the same summand retains the specified fraction on every cut. -/
def Recovery [Fintype J] (Y : (∀ x, D x) → ℂ) (T : J → (∀ x, D x) → ℂ)
    (S : C → Set F) (ρ : ℝ) : Prop :=
  ∃ j, ∀ c, ρ * (flatten Y (S c)).rank ≤
    (Fintype.card J : ℝ) * (flatten (T j) (S c)).rank

end

end TDCSG.Tensor.Laminar

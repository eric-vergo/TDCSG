/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureCodeRecovery
public import Mathlib.Analysis.Complex.Circle

/-!
# Collective permutations with two independent site phases

Erase one known register. On each surviving position use the same monomial
map taking the two input labels to two distinct output labels with unit phases.
Branches can differ in the erased bit, the permutation and both phases.
-/

@[expose] public section

open scoped ComplexConjugate

namespace TDCSG.Five.CollectivePhase

variable {n K : ℕ}

/-- A collective error on the two input sites. -/
structure Error where
  perm : Equiv.Perm ℂ
  α : Circle
  β : Circle

/-- The same phase is applied at every occurrence of the same input site. -/
noncomputable def Error.phase (g : Error) (n w : ℕ) : Circle :=
  g.α ^ (n - w) * g.β ^ w

/-- The physical ordered tuple, before multiplying its amplitude by the phase. -/
def Error.output (g : Error) (A B : ℂ) (x : Fin n → Bool) : Fin n → ℂ :=
  fun j ↦ g.perm (if x j then B else A)

/-- Pair two conditional outputs against a kernel on physical tuples.
The first slot is conjugate linear. -/
noncomputable def pairing (V : Fin K → (Fin (n + 1) → Bool) → ℂ)
    (i : Fin (n + 1)) (b d : Bool) (A B : ℂ) (g h : Error)
    (k l : Fin K) (F : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) : ℂ :=
  ∑ x, ∑ y, conj (erasureSlice V i b k x) * erasureSlice V i d l y *
    (conj (g.phase n (binaryWeight x) : ℂ) * (h.phase n (binaryWeight y) : ℂ) *
      F (g.output A B x) (h.output A B y))

/-- The physical scalar product counts collisions on all output sites. -/
noncomputable def collision (x y : Fin n → ℂ) : ℂ := by
  classical
  exact if x = y then 1 else 0

/-- Knill–Laflamme conditions for all pairs of monomial errors at the same known loss. -/
def KL (A B : ℂ) (V : Fin K → (Fin (n + 1) → Bool) → ℂ) : Prop :=
  ∀ i b d g h, ∃ c : ℂ, ∀ k l,
    pairing V i b d A B g h k l collision = if k = l then c else 0

/-- Trace out the lost bit, allowing the error to depend on it.
The decoder depends only on the known position. -/
def Recovers (V : Fin K → (Fin (n + 1) → Bool) → ℂ) : Prop :=
  ∀ i, ∃ recover : ErasureRecovery n K, ∀ A B : ℂ, A ≠ B →
    ∀ (g : Bool → Error) (k l j j' : Fin K),
      (∑ b : Bool, pairing V i b b A B (g b) (g b) k l (fun x y ↦ recover x y j j')) =
        if k = j ∧ l = j' then 1 else 0

/-- Feasible logical dimensions at a fixed pair of sites. -/
def dimensions (n : ℕ) (A B : ℂ) : Set ℕ :=
  {K | ∃ V : Fin K → (Fin (n + 1) → Bool) → ℂ, ErasureIsometry V ∧ KL A B V}

end TDCSG.Five.CollectivePhase

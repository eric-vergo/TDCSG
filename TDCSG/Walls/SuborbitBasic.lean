/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Finite support and permutation errors

The physical labels form an arbitrary set. Only the support of the code
and the logical dimension are required to be finite.
-/

@[expose] public section

open scoped Matrix

namespace TDCSG.Suborbit

variable {X : Type*} {k d : ℕ}

open Classical in
/-- Restrict a permutation matrix to the listed sites on both sides.
Images outside the support give zero columns. -/
noncomputable def kernel (f : Fin k ↪ X) (g : Equiv.Perm X) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ if g (f j) = f i then 1 else 0

/-- At each listed site the stabilizer has at least `n` distinct images
of each other listed site. These images can leave the support. -/
def Separated (G : Subgroup (Equiv.Perm X)) (f : Fin k ↪ X) (n : ℕ) : Prop :=
  ∀ i q, i ≠ q → ∃ g : Fin n → G, (∀ a, (g a).val (f q) = f q) ∧
    Function.Injective (fun a ↦ (g a).val (f i))

/-- The indicator vector of a subset of the listed sites. -/
noncomputable def indicator (B : Finset (Fin k)) : Fin k → ℂ :=
  fun i ↦ if i ∈ B then 1 else 0

/-- The matrix of ones on `B × B` and zeros elsewhere. -/
noncomputable def block (B : Finset (Fin k)) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.vecMulVec (indicator B) (star (indicator B))

/-- Knill–Laflamme for orthonormal code columns and all errors in a group.
Relative errors range over the group itself. -/
def KL (G : Subgroup (Equiv.Perm X)) (f : Fin k ↪ X) (C : Matrix (Fin k) (Fin d) ℂ) : Prop :=
  Cᴴ * C = 1 ∧ ∀ g : G, ∃ z : ℂ, Cᴴ * kernel f g.val * C = z • (1 : Matrix (Fin d) (Fin d) ℂ)

end TDCSG.Suborbit

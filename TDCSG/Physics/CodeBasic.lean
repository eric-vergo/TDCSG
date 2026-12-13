/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Binary necklaces

Indexing a word by every cyclic shift gives a uniform superposition when
the shifts are distinct. Equal weights will give equal one-site counts.
-/

@[expose] public section

namespace TDCSG.Physics.Code

variable {n : ℕ}

/-- Read a word starting at cyclic offset `i`. -/
def shift (w : Fin n → Bool) (i j : Fin n) : Bool := w (i + j)

/-- Number of set bits. -/
def weight (w : Fin n → Bool) : ℕ := ∑ j, (w j).toNat

/-- Two primitive words with disjoint rotation orbits and the same weight. -/
structure Necklace (w : Bool → Fin n → Bool) : Prop where
  separated : Function.Injective (fun p : Bool × Fin n => shift (w p.1) p.2)
  balanced : weight (w false) = weight (w true)

/-- Two six-bit records in chronological order, with false standing for zero. -/
def six (b : Bool) (j : Fin 6) : Bool :=
  decide (j = 1 ∨ j = 4 ∨ j = if b then 2 else 3)

theorem six_necklace : Necklace six where
  separated := by
    intro p q h
    exact (by decide : ∀ p q : Bool × Fin 6,
      shift (six p.1) p.2 = shift (six q.1) q.2 → p = q) p q h
  balanced := by decide

end TDCSG.Physics.Code

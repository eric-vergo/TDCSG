/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# The permutation matching qubit

The two triples are ordered. Each triple is a permutation of the same three colors.
We use the six affine maps of the three-element field as the permutation table.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TDCSG.MatchingCode

abbrev Color := Fin 3
abbrev Slot := Bool × Color
abbrev Row := Bool × Color
abbrev Sheet := Row × Row

/-- A permutation of three symbols, with the sign bit first. -/
def read (r : Row) (i : Color) : Color := if r.1 then r.2 - i else r.2 + i

/-- Left, then right, with exact labels. -/
def word (x : Sheet) (p : Slot) : Color := read (if p.1 then x.2 else x.1) p.2

/-- The matching has odd parity just when the row signs disagree. -/
def odd (x : Sheet) : Bool := x.1.1 != x.2.1

/-- The odd matching sends left position i to 1-i-k on the right. -/
def index (x : Sheet) : Color :=
  1 + if x.1.1 then x.2.2 - x.1.2 else x.1.2 - x.2.2

/-- A primitive cube root of unity. -/
def ω : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

/-- The raw amplitude. Divide each column by √18. -/
def amp (b : Bool) (x : Sheet) : ℂ :=
  if odd x = b then (if b then ω ^ (index x).val else 1) else 0

/-- Matrix entry on the normalized code, with the first argument conjugated. -/
def entry (K : Sheet → Sheet → ℂ) (b c : Bool) : ℂ :=
  (∑ x, ∑ y, conj (amp b x) * amp c y * K x y) / 18

/-- Scalar compression, including both coherences. -/
def Scalar (K : Sheet → Sheet → ℂ) : Prop :=
  ∃ a : ℂ, ∀ b c, entry K b c = if b = c then a else 0

variable {α : Type*}

/-- Arbitrary two-site matrix entries at p and q. Collective output alphabets may
differ on the two sides of the test, including on symbols absent from the survivors. -/
def kernel (p q : Slot) (e f : Color ↪ α) (W : Color → Color → Color → Color → ℂ)
    (x y : Sheet) : ℂ := by
  classical
  exact if ∀ r, r ≠ p → r ≠ q → e (word x r) = f (word y r)
    then W (word x p) (word x q) (word y p) (word y q) else 0

/-- Full two-site operator test with identical motion within each surviving block. -/
def TwoSiteKL (α : Type*) : Prop :=
  ∀ p q : Slot, p ≠ q → ∀ (e f : Color ↪ α) W, Scalar (kernel p q e f W)

/-- Orthonormality before any losses. -/
def Isometry : Prop :=
  ∀ b c, entry (fun x y ↦ if x = y then 1 else 0) b c = if b = c then 1 else 0

end TDCSG.MatchingCode

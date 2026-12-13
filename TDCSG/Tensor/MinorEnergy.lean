/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Energy and arithmetic constraints on a flattening

All coordinates use the fixed bases in which divisibility is imposed.
-/

@[expose] public section

open Matrix

namespace TDCSG.Tensor

noncomputable section

variable {X Y : Type*}

/-- Squared Frobenius norm. -/
def energy [Fintype X] [Fintype Y] (T : Matrix X Y ℝ) : ℝ :=
  ∑ x, ∑ y, (T x y) ^ 2

/-- Each entry belongs to the lattice `c ℤ`. -/
def OnGrid (c : ℝ) (T : Matrix X Y ℝ) : Prop :=
  ∀ x y, ∃ z : ℤ, T x y = c * z

/-- The fraction of cut rank in the two-error bound. -/
def retained (b q : ℕ) (ε : ℝ) : ℝ :=
  (1 - ε ^ 2) * (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + b)

/-- Target statement for a cut with disjoint copies of an identity matrix.
The last energy equality accounts for all the nonzero entries. -/
def RobustCut {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    [Nonempty A] [Nonempty B] [Fintype X] [Fintype Y]
    (row : A × K → X) (col : B × K → Y) (T : Matrix X Y ℝ) : Prop :=
  Function.Injective row → Function.Injective col →
  (∀ a b i j, T (row (a, i)) (col (b, j)) = if i = j then 1 else 0) →
  energy T = (Fintype.card A : ℝ) * Fintype.card B * Fintype.card K →
  ∀ (Z G E : Matrix X Y ℝ) (b q : ℕ) (ε : ℝ), 0 < q → 0 ≤ ε → ε < 1 →
    T = Z + G + E → OnGrid ((2 ^ b)⁻¹) Z → OnGrid (2 ^ q) G →
    energy E ≤ ε ^ 2 * energy T → retained b q ε * Fintype.card K ≤ (Z.rank : ℝ)

end

end TDCSG.Tensor

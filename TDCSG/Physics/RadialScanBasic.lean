/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# The saturated tangent return matrix

The winding labels 1 through `n + 1` are indexed by `Fin (n + 1)`.
Each allowed edge has two choices of source side, except on the saturation
line, where the source must be on the upper side.
-/

@[expose] public section

open scoped Matrix

namespace TDCSG.Physics.RadialScan

/-- Multiplicities of source sides in the saturated tangent subsystem. -/
def edge (R : Type*) [OfNat R 0] [OfNat R 1] [OfNat R 2] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ if i.val + j.val < n then 2 else if i.val + j.val = n then 1 else 0

theorem edge_apply_rev (R : Type*) [OfNat R 0] [OfNat R 1] [OfNat R 2]
    {n : ℕ} (i j : Fin (n + 1)) :
    edge R n i j.rev = if i < j then 2 else if i = j then 1 else 0 := by
  have hlt : i.val + j.rev.val < n ↔ i < j := by
    simp only [Fin.val_rev, Fin.lt_def]
    have := j.isLt
    omega
  have heq : i.val + j.rev.val = n ↔ i = j := by
    simp only [Fin.val_rev, Fin.ext_iff]
    have := j.isLt
    omega
  simp only [edge, hlt, heq]

theorem edge_transpose (R : Type*) [OfNat R 0] [OfNat R 1] [OfNat R 2] (n : ℕ) :
    (edge R n)ᵀ = edge R n := by
  ext i j
  simp [edge, Nat.add_comm]

/-- The weighted count of marked returns of the physical word to power `p + 1`.
The first site is anchored to the first winding bin. The following site contributes
the profile weight, and the remaining `2 * p + 1` half-steps close the return. -/
def anchored {R : Type*} [Semiring R] {n : ℕ}
    (w : Fin (n + 1) → R) (p : ℕ) : R :=
  ∑ i, (w i * edge R n 0 i) * (edge R n ^ (2 * p + 1)) i 0

end TDCSG.Physics.RadialScan

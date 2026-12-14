/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinResolutionPixel

/-!
# An independent quantum reference for a tenfold pixel

Count zeros in the moving-frame basis. After extracting one common phase,
a zero contributes the slope and a one contributes one. In each reference
charge use the normalized projection of the fixed pure reference as basis
vector, absorbing all relative phases into these vectors. The data spin is
unencoded. Columns with bit zero and charge index j use reference charge j,
those with bit one use j + 1, so both have the same total charge.
-/

@[expose] public noncomputable section

open TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.SpinDoublet.Reference

open GoldenBridge

/-- The ten weights modulo ten. -/
abbrev Charge := Fin 10

/-- Norms of the ten charge components of an independent pure reference.
A charge is available exactly when its least weight is at most the spin count. -/
structure Profile (m : ℕ) where
  a : Charge → ℝ
  nonneg : ∀ j, 0 ≤ a j
  unit : ∑ j, a j ^ 2 = 1
  support : ∀ j, m < j.val → a j = 0

variable {m : ℕ}

/-- Cyclic overlap between the charge amplitudes and their shift. -/
def Profile.overlap (A : Profile m) : ℝ := ∑ j, A.a j * A.a (j + 1)

/-- A decoding isometry followed by discarding a finite environment. The
column indices are input bit and charge index. Rows are environment and
output bit. The Gram identity includes all cross terms. -/
structure Decoder where
  n : ℕ
  col : Fin 2 → Charge → Fin n → Fin 2 → ℂ
  gram : ∀ b j c k, ∑ e, ∑ o, col b j e o * conj (col c k e o) =
    if b = c ∧ j = k then 1 else 0

/-- Output amplitude projected onto the input spin, in a single total
charge, before multiplying by the corresponding character. -/
def project (A : Profile m) (D : Decoder) (v : SpinFiber) (e : Fin D.n) (j : Charge) : ℂ :=
  A.a j * v 0 * (conj (v 0) * D.col 0 j e 0 + conj (v 1) * D.col 0 j e 1) +
  A.a (j + 1) * v 1 * (conj (v 0) * D.col 1 j e 0 + conj (v 1) * D.col 1 j e 1)

/-- Pure-state fidelity after discarding the environment. The common factor
from a lift of phase s is (conj s)^(m+1) times its slope z = s². -/
def score (A : Profile m) (D : Decoder) (z : ℂ) (v : SpinFiber) : ℝ :=
  ∑ e, Complex.normSq (∑ j : Charge, z ^ j.val * project A D v e j)

/-- One fixed reference, with the decoding channel selected by the pixel. -/
def Guarantees {ι : Type*} (r : ℝ) (p : ℂ) (pixel : ℂ → ι) (A : Profile m)
    (D : ι → Decoder) (b : ℝ) : Prop :=
  ∀ (G : spinLiftGroup 10 r) (v : SpinFiber), IsPure v →
    b ≤ score A (D (pixel (G.val.1 p))) (spinLiftPhase G.val p ^ 2) v

/-- The proposed optimal overlap for m reference spins. -/
def optimum (m : ℕ) : ℝ := if m < 9 then Real.cos (Real.pi / (m + 2)) else 1

end TDCSG.SpinDoublet.Reference

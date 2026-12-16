/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeBound

/-! # Information in the erased bit of a qubit code -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

/-- Overlap with the reference Bell pair, retaining the decoder failure branch. -/
def bell {B : Type} [Fintype B] (V : Fin 2 → Word 3 → ℂ) (t : Fin 3)
    (D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) B) : ℝ :=
  ‖env D (branch V {t}) 0 0 + env D (branch V {t}) 1 1‖ ^ 2 / 4

variable {m : ℕ}

/-- Compressed matrix unit on the lost qubit. -/
def gram (V : Fin 2 → Word m → ℂ) (t : Fin m) (i j : Fin 2) (a b : Bool) : ℂ :=
  unitGram V {t} (fun _ ↦ a) (fun _ ↦ b) i j

/-- Squared differences of the diagonal blocks and the full logical cross term. -/
def leak (V : Fin 2 → Word m → ℂ) (t : Fin m) : ℝ :=
  ∑ a, ∑ b, (Complex.normSq (gram V t 0 0 a b - gram V t 1 1 a b) / 4 +
    Complex.normSq (gram V t 0 1 a b))

end TDCSG.Tiling.SpinFlip

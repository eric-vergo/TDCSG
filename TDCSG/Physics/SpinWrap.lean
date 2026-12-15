/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrapLaw
public import TDCSG.Physics.SpinWrapCycle
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Comparing a signed return with a reference

A single site's spin projector is unchanged by a wrap sign. A balanced reference
arm reads the real overlap of the two environment states, with the sign attached.
-/

@[expose] public noncomputable section

open TDCSG.Family
open scoped ComplexConjugate InnerProductSpace
namespace TDCSG.Physics.SpinWrap

/-- On the working spinor alone every density-matrix entry forgets the full-lap sign. -/
theorem density_entry (b : Bool) (v : SpinFiber) (i j : Fin 2) :
    (if b then -v else v) i * conj ((if b then -v else v) j) = v i * conj (v j) := by
  cases b <;> simp

/-- Balanced recombination of two paths sharing the normalized system output.
The remaining normalized environment records are allowed to differ. -/
theorem bright {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : Bool) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + (if b then -v else v)‖ ^ 2 / 4 =
      (1 + (if b then -1 else 1) * (⟪u, v⟫_ℂ).re) / 2 := by
  rw [norm_add_sq (𝕜 := ℂ)]
  cases b <;> simp [hu, hv, inner_neg_right] <;> ring

end TDCSG.Physics.SpinWrap

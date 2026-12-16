/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleDistanceReduction
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Rational complex approximations for the four sample frequencies
-/

@[expose] public section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-- Gaussian integer numerators for the four rounded frequencies. -/
def roundedNumerator : Fin 4 → GaussianInt :=
  ![⟨-984209, 177007⟩, ⟨150077, 988674⟩, ⟨645397, 763847⟩, ⟨919702, 392617⟩]

/-- The rational complex approximations to the four stride-three nodes. -/
noncomputable def roundedNode (j : Fin 4) : ℂ :=
  GaussianInt.toComplex (roundedNumerator j) / 1000000

/-- The difference matrix at the four rational complex approximations. -/
noncomputable def roundedMatrix (S : Finset (Fin 12)) (h : (differences S).card = 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦
    let t := (differences S).orderEmbOfFin h i
    roundedNode j ^ (t : ℕ) - roundedNode j ^ (anchor S t : ℕ)

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Plane waves on the complex plane

The character with parameter `a` has phase `2π Re(a z)`. It has unit modulus
and sends addition to multiplication. We also use sums over a finite family of
parameters dilated by a real frequency.
-/

@[expose] public section

open Complex
open scoped Real

namespace TDCSG.Five

/-- The plane wave with phase `2π Re(a z)`. -/
noncomputable def planeWave (a z : ℂ) : ℂ :=
  Complex.exp (2 * π * I * ((a * z).re : ℂ))

/-- The sum of the plane waves with parameters `k * a j`. -/
noncomputable def waveSum {ι : Type*} [Fintype ι] (a : ι → ℂ) (k : ℝ) (z : ℂ) : ℂ :=
  ∑ j, planeWave (k * a j) z

theorem norm_planeWave (a z : ℂ) : ‖planeWave a z‖ = 1 := by
  simp [planeWave, Complex.norm_exp]

theorem planeWave_add (a z w : ℂ) : planeWave a (z + w) = planeWave a z * planeWave a w := by
  rw [planeWave, planeWave, planeWave, mul_add, add_re, ofReal_add, mul_add, Complex.exp_add]

@[fun_prop]
theorem continuous_planeWave (a : ℂ) : Continuous (planeWave a) := by
  unfold planeWave
  fun_prop

@[fun_prop]
theorem continuous_waveSum {ι : Type*} [Fintype ι] (a : ι → ℂ) (k : ℝ) :
    Continuous (waveSum a k) := by
  unfold waveSum
  fun_prop

end TDCSG.Five

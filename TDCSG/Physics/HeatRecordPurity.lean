/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HeatRecordRecovery
public import TDCSG.Walls.SpinOddsBasic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The same heat reading in two instruments

The probe acts on a fresh copy of each distance. The coherent Gram matrix
retains phases that drop out of its second trace.
-/

@[expose] public section

namespace TDCSG.Physics.HeatRecord

open Finset Continuation.MultiplicativeSpectrum Exterior.SpinOdds
open scoped ComplexConjugate

noncomputable section

variable {N : ℕ}

/-- Calibrated coherent-state overlap at inverse width `t`. -/
def overlap (t : ℝ) (z w : ℂ) : ℂ :=
  Complex.exp (t * (conj z * w - (Complex.normSq z + (Complex.normSq w : ℂ)) / 2))

theorem overlap_cycle (t : ℝ) (z w : ℂ) :
    overlap t z w * overlap t w z = Real.exp (-t * dist z w ^ 2) := by
  rw [overlap, overlap, ← Complex.exp_add, Complex.ofReal_exp, dist_eq_norm,
    ← Complex.normSq_eq_norm_sq]
  congr 1
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, map_sub]
  ring

/-- The Gram matrix divided by the number of preparations. -/
def gram (X : Fin N → ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ overlap t (X i) (X j) / N

/-- Purity on the finite Gram side is the ordered Gaussian reading. -/
theorem gram_purity (X : Fin N → ℂ) (t : ℝ) :
    (gram X t ^ 2).trace = (heat X t : ℂ) := by
  rw [pow_two, Matrix.trace, heat, Fintype.sum_prod_type]
  push_cast
  simp only [Matrix.diag_apply, Matrix.mul_apply, gram, Matrix.of_apply, div_mul_div_comm,
    overlap_cycle, pairDistance, ← sum_div, pow_two, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg]

/-- A radial probe on all ordered pair separations, with its reference gain removed. -/
def calibratedOdds (X : Fin N → ℂ) (R t : ℝ) : ℂ :=
  (∑ ij : Fin N × Fin N, (Real.exp (-t * R ^ 2) : ℂ) *
    odds R t⁻¹ (dist (X ij.1) (X ij.2))) / (N : ℂ) ^ 2

theorem odds_eq_heat (X : Fin N → ℂ) (R t : ℝ) :
    calibratedOdds X R t = (heat X t : ℂ) := by
  have h (u : ℝ) : (Real.exp (-t * R ^ 2) : ℂ) * odds R t⁻¹ u =
      (Real.exp (-t * u ^ 2) : ℂ) := by
    rw [odds, ← Complex.ofReal_mul, ← Real.exp_add, div_inv_eq_mul]
    congr 2
    ring
  simp only [calibratedOdds, heat, h, pairDistance, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- After calibration, the reference radius can be arbitrary. -/
theorem odds_eq_purity (X : Fin N → ℂ) (R t : ℝ) :
    calibratedOdds X R t = (gram X t ^ 2).trace := by rw [gram_purity, odds_eq_heat]

end

end TDCSG.Physics.HeatRecord

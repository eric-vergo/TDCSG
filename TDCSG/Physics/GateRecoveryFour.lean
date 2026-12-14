/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.GateRecovery
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp two-period recovery at four bins

A width-two gate and the unrestricted readings give a square observation matrix.
The last inverse row attains its full absolute sum on bounded raw errors.
-/

@[expose] public section

open scoped Matrix

namespace TDCSG.Physics.RadialScan

/-- The first two unrestricted counts, then the first two width-two counts. -/
def fourBinReadout (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![gatedCount 4 w 0, gatedCount 4 w 1, gatedCount 2 w 0, gatedCount 2 w 1]

private def fourBinMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![13, 9, 5, 1;
    309, 221, 101, 13;
    8, 8, 5, 1;
    224, 192, 101, 13]

private noncomputable def fourBinInverse : Matrix (Fin 4) (Fin 4) ℝ :=
  !![29 / 60, -1 / 60, -29 / 60, 1 / 60;
    -17 / 12, 1 / 12, 17 / 12, -1 / 12;
    50 / 27, -4 / 27, -239 / 108, 19 / 108;
    -242 / 135, 28 / 135, 2483 / 540, -187 / 540]

private theorem fourBinReadout_eq (w : Fin 4 → ℝ) :
    fourBinReadout w = fourBinMatrix *ᵥ w := by
  have ha : edge ℝ 3 = !![2, 2, 2, 1; 2, 2, 1, 0; 2, 1, 0, 0; 1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [edge]
  have hb : Finset.univ.filter (fun i : Fin 4 ↦ i.val < 2) = {0, 1} := by
    ext i
    fin_cases i <;> decide
  unfold fourBinReadout
  simp only [gatedCount, hb]
  funext i
  fin_cases i <;>
    simp [fourBinMatrix, ha, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pow_succ,
      Matrix.mul_apply] <;> ring

private theorem fourBinInverse_mul : fourBinInverse * fourBinMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourBinInverse, fourBinMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

private theorem fourBinInverse_row_bound (i : Fin 4) :
    ∑ j, |fourBinInverse i j| ≤ (125 : ℝ) / 18 := by
  fin_cases i <;> norm_num [fourBinInverse, Fin.sum_univ_succ, abs_div]

/-- For the two physical periods at four bins, width two has sharp raw error
amplification `125 / 18` for arbitrary decoders. -/
theorem fourBin_half_gate_optimal :
    (∃ decode : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      ∀ (w data : Fin 4 → ℝ) (ε : ℝ),
        (∀ j, |data j - fourBinReadout w j| ≤ ε) →
        ∀ i, |decode data i - w i| ≤ (125 / 18) * ε) ∧
    (∀ (decode : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (K : ℝ),
      (∀ w : Fin 4 → ℝ, (∀ j, |fourBinReadout w j| ≤ 1) →
        ∀ i, |decode 0 i - w i| ≤ K) → 125 / 18 ≤ K) := by
  constructor
  · refine ⟨fun data ↦ fourBinInverse *ᵥ data, ?_⟩
    intro w data ε herr i
    have hε : 0 ≤ ε := (abs_nonneg _).trans (herr 0)
    have hdecode : fourBinInverse *ᵥ fourBinReadout w = w := by
      rw [fourBinReadout_eq, Matrix.mulVec_mulVec, fourBinInverse_mul, Matrix.one_mulVec]
    have hsub : (fourBinInverse *ᵥ data) i - w i =
        ∑ j, fourBinInverse i j * (data j - fourBinReadout w j) := by
      rw [← congrFun hdecode i]
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    calc
      |(fourBinInverse *ᵥ data) i - w i| ≤
          ∑ j, |fourBinInverse i j| * |data j - fourBinReadout w j| := by
        rw [hsub]
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun j ↦ fourBinInverse i j * (data j - fourBinReadout w j)) Finset.univ
      _ ≤ ∑ j, |fourBinInverse i j| * ε := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (herr j) (abs_nonneg _)
      _ ≤ 125 / 18 * ε := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (fourBinInverse_row_bound i) hε
  · intro decode K h
    let w : Fin 4 → ℝ := ![-1, 3, -79 / 18, 125 / 18]
    have hpos (j : Fin 4) : |fourBinReadout w j| ≤ 1 := by
      rw [fourBinReadout_eq]
      fin_cases j <;> norm_num [w, fourBinMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hneg (j : Fin 4) : |fourBinReadout (-w) j| ≤ 1 := by
      rw [fourBinReadout_eq, Matrix.mulVec_neg, Pi.neg_apply, abs_neg, ← fourBinReadout_eq]
      exact hpos j
    have hu := (abs_le.mp (h w hpos 3)).1
    have hv := (abs_le.mp (h (-w) hneg 3)).2
    change -K ≤ decode 0 3 - 125 / 18 at hu
    change decode 0 3 - -(125 / 18) ≤ K at hv
    linarith

end TDCSG.Physics.RadialScan

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks of finite frames and hidden-loss ordering -/

namespace TDCSG.FrameReview

open Set Metric Matrix Supercritical
open Tiling.Distance Tiling.SpinFlip Tiling.SpinReference

open scoped Real

section FiniteFrames

open CriticalRadius (cyclotomicField)
open CriticalRadius.FiniteWindow

private theorem ordersThreeFive : Orders 3 5 :=
  ⟨by decide, by decide, by decide⟩

theorem mixedBoundary :
    (∀ h < limit 3 5, ∀ r, Finite (GG 3 5 h r)) ∧
      ∃ x, (orbit 3 5 (limit 3 5) (limit 3 5 + 2) x).Infinite := by
  refine ⟨?_, exists_infinite_orbit ordersThreeFive le_rfl⟩
  intro h hh r
  obtain ⟨d, hd⟩ := uniform_bound ordersThreeFive hh
  exact finite_of_encard_orbit_le d (hd h le_rfl r)

theorem mixedThresholdWitness :
    ∃ x ∈ cyclotomicField 15,
      (17 : ℕ∞) ≤ (frames 3 5 (closedBall x (threshold 3 5 1))).encard ∧
      IsAlgebraic ℚ (threshold 3 5 1) ∧ threshold 3 5 1 < limit 3 5 := by
  obtain ⟨x, hx⟩ := (isLeast_threshold ordersThreeFive 1).1
  exact ⟨x, (mem_field ordersThreeFive hx).1, hx,
    isAlgebraic_threshold ordersThreeFive 1, threshold_lt_limit ordersThreeFive 1⟩

private theorem admissibleFive : Admissible 5 5 := by
  exact ⟨by decide, by decide, by decide⟩

theorem pentagonEndpoint :
    2 * Real.sin (2 * π / 5) < endpoint 5 ∧
      (∀ r, Finite (GG 2 5 (endpoint 5) r)) ∧
      ∃ x, (40051 : ℕ∞) ≤ (frames 2 5 (closedBall x (endpoint 5))).encard := by
  exact ⟨second_chord_lt_endpoint admissibleFive,
    finite_window admissibleFive le_rfl,
    (isLeast_threshold (half_orders admissibleFive) 40040).1⟩

end FiniteFrames

section HiddenLoss

open Walls.HiddenSpin

theorem orderSeparation :
    (∃ D : Receiver Bool, ∀ t,
      1 / 2 < bell (cyclic encoder t) 0 D) ∧
    (∀ (B : Type) [Fintype B] (D : Receiver B), ∃ t,
      bell (increasing encoder t) 0 D ≤ 1 / 2) := by
  constructor
  · obtain ⟨D, hD⟩ := Walls.HiddenSpin.attain
    refine ⟨D, fun t ↦ ?_⟩
    linarith [(hD t).1.bell_bound, Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 3)]
  intro B _ D
  by_contra! h
  linarith [increasing_bound D, h 0, h 1]

theorem originalBelowHalf (B : Type) [Fintype B] (D : Receiver B) :
    ∃ t, bell (cyclic sixWordCode t) 0 D < 1 / 2 := by
  by_contra! h
  have hb := original_bound D _ h
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith

end HiddenLoss

section Quartic

open Walls.SpinQuartic

/-- In the middle flattening the four nonzero amplitudes form a diagonal. -/
private def sparse : Code := fun i w ↦
  if i = (if w 0 then 1 else 0) ∧ w 1 = w 2 then
    if w 0 && w 2 then -1 else 1
  else 0

private def diagonalSigns (j : Index) : ℂ := if j = (1, true) then -1 else 1

private theorem sparseMiddle :
    increasing sparse 1 = Matrix.diagonal diagonalSigns := by
  ext ⟨i, b⟩ ⟨j, a⟩
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> rfl

private theorem sparseMiddleDet : (increasing sparse 1).det = -1 := by
  rw [sparseMiddle, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two]
  norm_num [diagonalSigns, Fintype.prod_bool]

private theorem sparseMiddleQuadratic : quadratic (increasing sparse 1) = 0 := by
  rw [sparseMiddle]
  norm_num [quadratic, kernel, sharp_apply, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, diagonalSigns, Tiling.SpinFlip.flip, sign]

theorem sparseQuarticProbe :
    (increasing sparse 1).det = -1 ∧
    (cyclic sparse 1).det = 1 ∧
    quadratic (increasing sparse 0) = 0 ∧
    ¬ ∃ c : ℂ, c ≠ 0 ∧
      ∀ t, quartic (increasing sparse t) = c * (increasing sparse t).det := by
  have hq : quadratic (increasing sparse 0) = 0 :=
    (increasing_quadratic_eq sparse 1).symm.trans sparseMiddleQuadratic
  refine ⟨sparseMiddleDet, ?_, hq, ?_⟩
  · rw [cyclic_det_one, sparseMiddleDet, neg_neg]
  rintro ⟨c, hc, h⟩
  exact no_common_ratio sparse c hc hq (by rw [sparseMiddleDet]; norm_num) h

end Quartic

#print axioms mixedBoundary
#print axioms mixedThresholdWitness
#print axioms pentagonEndpoint
#print axioms orderSeparation
#print axioms originalBelowHalf
#print axioms sparseQuarticProbe
#print axioms CriticalRadius.FiniteWindow.group_iff
#print axioms Walls.HiddenSpin.optimal_fidelity
#print axioms Walls.HiddenSpin.optimal_gap
#print axioms Walls.HiddenSpin.optimal_diamond
#print axioms Walls.HiddenSpin.increasing_pauli
#print axioms Walls.SpinQuartic.increasing_quartic_relation

end TDCSG.FrameReview

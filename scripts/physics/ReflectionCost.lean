/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.ReflectionCost
import Mathlib.Tactic

noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder
open TDCSG.Physics TDCSG.Physics.SurplusMemory TDCSG.Physics.ReflectionCost

#print axioms route_gram
#print axioms erased_entries
#print axioms difference
#print axioms compression_rank
#print axioms sum_abs_diag_le
#print axioms test_bound
#print axioms test_exact
#print axioms encoder_gram
#print axioms encoder_compression
#print axioms encoded_gram
#print axioms lower
#print axioms attain
#print axioms ReflectionCost.minimum
#print axioms zero_iff

example (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ¬∃ V : Matrix (Fin 9) (Fin 6) ℂ, Vᴴ * V = 1 ∧
      ∃ (σ : Matrix Bool Bool ℂ) (hσ : σ.PosSemidef), σ.trace = 1 ∧ cost p V hσ = 0 := by
  rw [zero_iff hp hp' (by decide)]
  decide

/-- A relative phase on two reversed physical rows makes the transpose visible. -/
private def probe : Matrix (Fin 9) (Fin 2) ℂ :=
  of fun x i ↦ if i = 0 then (if x = 0 then 1 else 0) else (if x = 8 then Complex.I else 0)

private theorem probe_gram : probeᴴ * probe = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [probe, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

private theorem probe_compression :
    (probeᴴ * J * probe) 0 1 = Complex.I ∧ compression probe 0 1 = -Complex.I := by
  have h (x : Fin 9) (i : Fin 2) : (J * probe) x i = probe x.rev i := by
    simp [Matrix.mul_apply, J, RouteOverlap.write_apply, Fin.rev_eq_iff]
  rw [compression, Matrix.mul_assoc]
  simp only [transpose_apply, Matrix.mul_apply (M := probeᴴ), h, conjTranspose_apply]
  norm_num [probe, Fin.sum_univ_succ, Fin.rev]

example : erasedRef (route (1 / 2) * probe) (false, 0) (true, 1) = -Complex.I / 4 := by
  rw [erased_entries probe probe_gram, show pureRoute (1 / 2) false true = 1 / 2 by
    change (Real.sqrt (1 / 2 : ℝ) : ℂ) * star (Real.sqrt (1 - 1 / 2 : ℝ) : ℂ) = 1 / 2
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_comm]
    exact pairWeight_square]
  simp only [Bool.false_eq_true, ↓reduceIte, probe_compression.2]
  push_cast
  ring

/-- A complex, coherent comparison state. -/
private def phase (r : Bool) : ℂ := if r then Complex.I * pairWeight else pairWeight

example : (vecMulVec phase (star phase)).trace = 1 ∧
    vecMulVec phase (star phase) false true = -Complex.I / 2 := by
  have h : pairWeight * conj pairWeight = 1 / 2 := (mul_comm _ _).trans pairWeight_square
  simp [trace, phase, vecMulVec_apply]
  constructor
  · linear_combination 2 * h - (pairWeight * conj pairWeight) * Complex.I_sq
  · linear_combination -Complex.I * h

example (V : Matrix (Fin 9) (Fin 6) ℂ) (hV : Vᴴ * V = 1) :
    1 / 3 ≤ cost (1 / 2) V (posSemidef_vecMulVec_self_star phase) := by
  have h := lower (by norm_num : (0 : ℝ) ≤ 1 / 2) V hV (posSemidef_vecMulVec_self_star phase)
  norm_num at h
  exact h

example (p : ℝ) (hp : 0 ≤ p) :
    cost p (encoder (by decide : 5 ≤ 9)) (pureRoute_posSemidef p) = 0 := by
  rw [attain hp]
  norm_num

example : cost (1 / 2) (encoder (by decide : 6 ≤ 9)) (pureRoute_posSemidef (1 / 2)) = 1 / 3 := by
  rw [attain (by norm_num)]
  norm_num

example :
    cost (1 / 5) (encoder (by decide : 9 ≤ 9)) (pureRoute_posSemidef (1 / 5)) =
      32 / 45 := by
  rw [attain (by norm_num)]
  norm_num

example : cost 1 (encoder (by decide : 9 ≤ 9)) (pureRoute_posSemidef 1) = 0 := by
  rw [attain (by norm_num)]
  norm_num

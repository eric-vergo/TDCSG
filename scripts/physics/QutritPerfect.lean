/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.QutritPerfect
import Mathlib.Tactic

open Matrix TDCSG.Physics.SurplusMemory TDCSG.Physics.SurplusMemory.JointTail
open TDCSG.Physics.SurplusMemory.JointTail.Perfect
open TDCSG.Physics.SurplusMemory.MemoryTail
open scoped Matrix ComplexOrder ComplexConjugate

#print axioms Perfect.second_pure
#print axioms Perfect.factor
#print axioms Perfect.schmidt
#print axioms Perfect.exists_frame
#print axioms Perfect.Frame.difference
#print axioms Perfect.trace_test
#print axioms Perfect.product_iff
#print axioms Perfect.Frame.optimum
#print axioms Perfect.envelope
#print axioms Perfect.packed_isometry
#print axioms Perfect.packed_perfect
#print axioms Perfect.packed_optimum
#print axioms Perfect.product_attains
#print axioms qutrit_perfect
#print axioms qutrit_perfect_other
#print axioms qutrit_perfect_isLeast

noncomputable section

-- Different labels on the two erased qubits, no basis chosen for either target.
example (V : Matrix (Bool × Fin 2 × Bool) (Fin 3) ℂ) (hV : Vᴴ * V = 1)
    (σ : Matrix Bool Bool ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1)
    (he : err (other V) hτ = 0) : (1 + Real.sqrt 5) / 3 ≤ err V hσ :=
  qutrit_perfect hV (by simp) (by simp) (by simp) (by simp) hσ hτ hs ht he

-- Both norm tests evaluated on a single computational packing.
example : (packed 0 1)ᴴ * packed 0 1 = 1 ∧
    err (other (packed 0 1)) (basisState_posSemidef (0 : Fin 2)) = 0 ∧
    err (packed 0 1) (basisState_posSemidef (0 : Fin 2)) = (1 + Real.sqrt 5) / 3 :=
  ⟨packed_isometry (by norm_num), packed_perfect (by norm_num), product_attains⟩

-- The actual erased marginal need not minimize the error.
private def marginal := traceOut (erasedRef (packed 0 1))

example : (1 + Real.sqrt 5) / 3 <
    err (packed 0 1) (traceOut_posSemidef (erasedRef_posSemidef (packed 0 1))) := by
  have ht : marginal.trace = 1 := by
    rw [marginal, trace_traceOut, erasedRef_trace (packed_isometry (by norm_num))]
  have hm : marginal 0 0 = 2 / 3 := by
    norm_num [marginal, traceOut, erasedRef, reshape, packed, plane, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ]
  obtain ⟨hb, he⟩ := packed_optimum le_rfl zero_le_one (by norm_num)
    (traceOut_posSemidef (erasedRef_posSemidef (packed 0 1))) ht
  have hn : marginal ≠ target 0 1 := by
    intro h
    rw [h] at hm
    norm_num [target, QutritBlocks.weight] at hm
  simpa [value] using lt_of_le_of_ne hb (Ne.symm (mt he.mp hn))

-- A complex off-diagonal entry at a product endpoint gives strict inequality too.
private def ray : Fin 2 → ℂ := ![3 / 5, 4 * Complex.I / 5]

example : (1 + Real.sqrt 5) / 3 <
    err (packed 0 1) (posSemidef_vecMulVec_self_star ray) := by
  have ht : (vecMulVec ray (star ray)).trace = 1 := by
    simp only [trace, diag_apply, Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply]
    norm_num [ray]
    linear_combination -16 / 25 * Complex.I_sq
  have hn : vecMulVec ray (star ray) ≠ target 0 1 := by
    intro h
    have hx := congrArg (fun M ↦ (M 0 1).im) h
    norm_num [target, ray, vecMulVec_apply] at hx
  obtain ⟨hb, he⟩ := packed_optimum le_rfl zero_le_one (by norm_num)
    (posSemidef_vecMulVec_self_star ray) ht
  simpa [value] using lt_of_le_of_ne hb (Ne.symm (mt he.mp hn))

-- A nonsymmetric interior Schmidt pair has a nontrivial mixed optimum.
example (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    err (packed (3 / 5) (4 / 5)) hρ = (5 + Real.sqrt 221) / 15 ↔
      ρ = diagonal ![(106 / 175 : ℂ), 69 / 175] := by
  have he : value (3 / 5) (4 / 5) = (5 + Real.sqrt 221) / 15 := by
    unfold value
    rw [show (5 + 8 * (3 / 5) * (4 / 5) : ℝ) = 221 / 5 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [← he, (packed_optimum (by norm_num) (by norm_num) (by norm_num) hρ ht).2]
  norm_num [target, QutritBlocks.weight]

-- At a balanced normal only the maximally mixed density can attain 4/3.
example (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let z := Real.sqrt (1 / 2)
    4 / 3 ≤ err (packed z z) hρ ∧
      (err (packed z z) hρ = 4 / 3 ↔ ρ = diagonal ![(1 / 2 : ℂ), 1 / 2]) := by
  intro z
  have hp : 0 < z := by unfold z; positivity
  have hz : z ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have he : value z z = 4 / 3 := by
    unfold value
    rw [show 5 + 8 * z * z = 3 ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
    norm_num
  have hw : QutritBlocks.weight z z = 1 / 2 := by
    unfold QutritBlocks.weight
    rw [hz]
    field_simp
    ring
  have h := packed_optimum hp.le hp.le (by linarith) hρ ht
  simpa [he, target, hw] using h

namespace QutritSplit

/-- One column shared coherently between the two erased qubits. -/
def encoder (u v : ℝ) : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 3) ℂ :=
  of fun x i ↦ ![if x = (0, 0, 1) then 1 else 0,
    if x = (1, 0, 0) then (u : ℂ) else if x = (0, 1, 0) then v else 0,
    if x = (0, 0, 0) then 1 else 0] i

def cost (u : ℝ) : ℝ := (u ^ 2 + u * Real.sqrt (u ^ 2 + 4)) / 3

/-- Proposed two-positive-cut test, stated only. -/
def test : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → u ^ 2 + v ^ 2 = 1 →
    let V := encoder u v
    Vᴴ * V = 1 ∧ err V (basisState_posSemidef (0 : Fin 2)) = cost u ∧
      err (other V) (basisState_posSemidef (0 : Fin 2)) = cost v ∧
      cost u < (1 + Real.sqrt 5) / 3 ∧ (1 + Real.sqrt 5) / 3 < cost u + cost v

/-- Proposed strengthening over arbitrary targets, stated only. -/
def freeTargets : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → u ^ 2 + v ^ 2 = 1 →
    ∀ (σ τ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef),
      σ.trace = 1 → τ.trace = 1 →
        let E := err (encoder u v) hσ + err (other (encoder u v)) hτ
        cost u + cost v ≤ E ∧
          (E = cost u + cost v ↔ σ = basisState 0 ∧ τ = basisState 0)

#check test
#check freeTargets

end QutritSplit

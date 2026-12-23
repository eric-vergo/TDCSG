/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.QutritGap
import TDCSG.Physics.JointTail
import Mathlib.Tactic

open Matrix
open TDCSG.Physics.SurplusMemory TDCSG.Physics.SurplusMemory.JointTail
open scoped Matrix ComplexOrder

#print axioms trace_square_sub_le
#print axioms trace_square_decoupled
#print axioms trace_square_traceOut_le
#print axioms purity_other_le
#print axioms purity_transfer
#print axioms joint_purity
#print axioms qubit_transfer
#print axioms rank_min_bound
#print axioms erased_ray_le
#print axioms qubit_purity
#print axioms qutrit_tradeoff
#print axioms qutrit_joint
#print axioms qutrit_root
#print axioms qutrit_gap
#print axioms qutrit_bound
#print axioms qutrit_strict

private abbrev Encoder := Matrix (Bool × Fin 2 × Bool) (Fin 3) ℂ

example (V : Encoder) (hV : Vᴴ * V = 1) (σ : Matrix Bool Bool ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    2 / 3 < err V hσ + err (other V) hτ :=
  qutrit_strict hV (by simp) (by simp) (by simp) (by simp) hσ hτ hs ht

-- A perfect first cut leaves a positive cost on the second even with a free target.
example (V : Encoder) (hV : Vᴴ * V = 1) (σ : Matrix Bool Bool ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1)
    (he : err V hσ = 0) : 5 / 9 ≤ err (other V) hτ ^ 2 := by
  have h := qutrit_tradeoff hV (by simp) (by simp) (by simp) (by simp) hσ hτ hs ht
    (by rw [he]; norm_num)
  simpa [he] using h

-- At equal logical and common-survivor dimensions the purity test is compatible with zero.
example (V : Matrix (Bool × Bool × Bool) Bool ℂ) (hV : Vᴴ * V = 1)
    (σ τ : Matrix Bool Bool ℂ) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) :
    0 ≤ err V hσ ^ 2 + err (other V) hτ ^ 2 := by
  simpa using joint_purity hV hσ hτ hs ht

-- Forgetting the logical index in a complementary Gram matrix transposes the erased output.
-- The nonreal entry distinguishes that transpose from the untransposed matrix.
private def probe : Matrix (Unit × Unit) (Bool × Unit) ℂ :=
  of fun _ b ↦ if b.1 then Complex.I else 1

example : traceOut (probeᴴ * probe) false true = Complex.I ∧
    traceOut (exchange probe * (exchange probe)ᴴ) false true = -Complex.I := by
  simp [probe, traceOut, exchange, Matrix.mul_apply]

-- A single exact storage injection faces the bound for every second target.
example (f : Fin 3 ↪ Fin 2 × Bool) (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : τ.PosSemidef) (ht : τ.trace = 1) :
    err (store false f) (basisState_posSemidef false) = 0 ∧
    (Real.sqrt 401 - 3) / 21 ≤ err (other (store false f)) hτ := by
  have h := qutrit_root (store_isometry false f) (by simp) (by simp) (by simp) (by simp)
    (basisState_posSemidef false) hτ (by simp) ht
  rw [store_err, zero_add] at h
  exact ⟨store_err _ _, h⟩

-- Arbitrary mixed targets on three qubits with no preferred coordinate.
example (V : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 3) ℂ) (hV : Vᴴ * V = 1)
    (σ τ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) :
    81 / 100 < err V hσ + err (other V) hτ :=
  qutrit_gap hV (by simp) (by simp) (by simp) (by simp) hσ hτ hs ht

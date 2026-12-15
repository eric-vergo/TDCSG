/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.JointTail
import TDCSG.Physics.JointTailClip
import Mathlib.Tactic

open Matrix
open TDCSG.Physics.SurplusMemory TDCSG.Physics.SurplusMemory.MemoryTail
open TDCSG.Physics.SurplusMemory.JointTail
open scoped Matrix ComplexOrder Kronecker

#print axioms substate_bound
#print axioms measurement
#print axioms spectral
#print axioms one_direction
#print axioms operator_bound
#print axioms dimension_bound
#print axioms excess_decoupled
#print axioms transfer
#print axioms power_bound
#print axioms log_bound
#print axioms store_isometry
#print axioms store_erasedRef
#print axioms store_err
#print axioms separate
#print axioms basis_bound

private abbrev Encoder := Matrix (Bool × Bool × Bool) (Fin 3) ℂ
private theorem h : (basisState false).PosSemidef := basisState_posSemidef false

-- Separate physical encoders meet the two zero tail tests. No single encoder meets both.
example :
    spectralTail (decoupled_posSemidef (I := Fin 3) h).isHermitian 4 = 0 ∧
    (∃ V : Encoder, Vᴴ * V = 1 ∧ err V h = 0) ∧
    (∃ W : Encoder, Wᴴ * W = 1 ∧ err (other W) h = 0) ∧
    (∀ V : Encoder, Vᴴ * V = 1 → 2 / 3 ≤ err V h + err (other V) h) := by
  obtain ⟨⟨V, hV, he⟩, ht⟩ := separate (I := Fin 3) (S := Bool × Bool) false (by simp)
  refine ⟨by simpa using ht, ⟨V, hV, he⟩, ⟨other V, other_isometry hV, he⟩, ?_⟩
  intro W hW
  have hb := basis_bound hW false false
  norm_num at hb
  exact hb

-- Optimizing both targets cannot remove the obstruction.
example (V : Encoder) (hV : Vᴴ * V = 1) (σ τ : Matrix Bool Bool ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    3 / 7 ≤ err V hσ + err (other V) hτ := by
  have he := power_bound hV hσ hτ hs ht (q := 2 / 3) (by simp) (by norm_num) 2
  norm_num at he
  linarith

-- Exponential erased dimensions and fixed dimension ratio.
example (n : ℕ) (V : Matrix (Fin (2 ^ n) × Fin (2 ^ n) × Unit) Bool ℂ) (hV : Vᴴ * V = 1)
    (σ τ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    2 ≤ (err V hσ + err (other V) hτ) * (n + 2) := by
  have he := power_bound hV hσ hτ hs ht (q := 1 / 2) (by simp) (by norm_num) n
  norm_num [div_pow, div_mul_cancel₀] at he
  exact he

-- When the common survivor already stores the logical register, both cuts can be exact.
example : ∃ V : Matrix (Bool × Bool × Bool) Bool ℂ, Vᴴ * V = 1 ∧
    err V h = 0 ∧ err (other V) h = 0 := by
  let f : Bool ↪ Bool × Bool := ⟨fun i ↦ (false, i), fun _ _ he ↦ (Prod.mk.inj he).2⟩
  have he : other (store false f) = store false f := by
    ext ⟨a, b, c⟩ i
    simp [other, store, show f i = (false, i) from rfl, and_left_comm]
  exact ⟨store false f, store_isometry _ _, store_err _ _, he.symm ▸ store_err _ _⟩

#print axioms polar
#print axioms powers_stormer
#print axioms cross
#print axioms purification_bound

-- No erased-register dimension occurs in this strict gap.
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (V : Matrix (A × B × Unit) Bool ℂ) (hV : Vᴴ * V = 1)
    (σ : Matrix A A ℂ) (τ : Matrix B B ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    1 / 2 < err V hσ + err (other V) hτ := by
  have he := purification_bound hV hσ hτ hs ht
  norm_num at he
  have hh : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

-- A nonreal local factor distinguishes transpose from adjoint on the survivor index.
private def phase : Matrix Bool Bool ℂ :=
  of fun i j ↦ if i = j then 1 else if i then Complex.I else -Complex.I

private def probe : Matrix (Bool × Unit) (Unit × Unit) ℂ :=
  of fun x _ ↦ if x.1 then 1 else 0

example :
    exchange ((phase ⊗ₖ (1 : Matrix Unit Unit ℂ)) * probe) ((), ()) (false, ()) =
      -Complex.I ∧
    (exchange probe * (phaseᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ))) ((), ()) (false, ()) =
      Complex.I := by
  simp [phase, probe, exchange, Matrix.mul_apply, Fintype.sum_prod_type]

#print axioms Clip.generalized_inverse
#print axioms Clip.split_difference
#print axioms Clip.comparison
#print axioms clip_bound

-- With no target restriction the improved estimate strictly exceeds the power test.
example (V : Encoder) (hV : Vᴴ * V = 1) (σ τ : Matrix Bool Bool ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    3 / 7 < (12 / 25 : ℝ) ∧ 12 / 25 < err V hσ + err (other V) hτ := by
  have he := clip_bound hV hσ hτ hs ht
  norm_num at he
  have hh : Real.sqrt (19 / 3) < 63 / 25 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Real.sqrt_div (by norm_num)] at hh
  exact ⟨by norm_num, by linarith⟩

-- The gap persists with arbitrarily large erased registers.
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (V : Matrix (A × B × Unit) Bool ℂ) (hV : Vᴴ * V = 1)
    (σ : Matrix A A ℂ) (τ : Matrix B B ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1) :
    3 / 4 < err V hσ + err (other V) hτ := by
  have he := clip_bound hV hσ hτ hs ht
  norm_num at he
  have hh : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

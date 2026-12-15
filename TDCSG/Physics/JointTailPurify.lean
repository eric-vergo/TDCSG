/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailPurifyOverlap
import Mathlib.Tactic

/-!
# Two-cut trace error independent of the erased dimensions
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {A B C I S : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]

/-- The normalized encoder array with erased-reference rows and survivor columns. -/
def amplitude (V : Matrix (A × S) I ℂ) : Matrix (A × I) S ℂ :=
  ((Real.sqrt (Fintype.card I : ℝ) : ℂ)⁻¹) • reshape V

omit [Fintype A] [DecidableEq A] [DecidableEq I] [Nonempty I] in
/-- The row Gram matrix is the whole erased-reference marginal. -/
theorem amplitude_gram (V : Matrix (A × S) I ℂ) :
    amplitude V * (amplitude V)ᴴ = erasedRef V := by
  have h : (Real.sqrt (Fintype.card I : ℝ) : ℂ) * (Real.sqrt (Fintype.card I : ℝ) : ℂ) =
      (Fintype.card I : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  simp only [amplitude, erasedRef, conjTranspose_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, h]

omit [DecidableEq A] in
open scoped Classical in
/-- A maximally entangled input and an isometry give unit total mass. -/
theorem erasedRef_trace {V : Matrix (A × S) I ℂ} (hV : Vᴴ * V = 1) :
    (erasedRef V).trace = 1 :=
  (uniform_target V hV (Function.Embedding.refl A) univ (by simp) (p := 0) le_rfl).1

/-- Apply a local positive amplitude to a rectangular contraction. -/
def comparison (R : Matrix A A ℂ) (U : Matrix (A × I) S ℂ) :=
  (R ⊗ₖ (1 : Matrix I I ℂ)) * U

private lemma comparison_exists [DecidableEq S] {V : Matrix (A × S) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hs : σ.trace = 1) :
    ∃ (R : Matrix A A ℂ) (U : Matrix (A × I) S ℂ), R.PosSemidef ∧
      (R * R).trace.re = (Fintype.card I : ℝ)⁻¹ ∧ (1 - Uᴴ * U).PosSemidef ∧
      pairing (comparison R U) (comparison R U) ≤ 1 ∧
      2 - err V hσ ≤ 2 * pairing (amplitude V) (comparison R U) := by
  obtain ⟨U, hu, hgram, h₁, h₂⟩ := polar (amplitude V)
  obtain ⟨R, hr, hsq⟩ := root_exists
    (hσ.smul (show (0 : ℂ) ≤ (Fintype.card I : ℂ)⁻¹ by positivity))
  let T := R ⊗ₖ (1 : Matrix I I ℂ)
  have hT : T.PosSemidef := hr.kronecker PosSemidef.one
  have ht : T * T = decoupled (I := I) σ := by
    unfold T
    rw [← mul_kronecker_mul, Matrix.one_mul, hsq, decoupled, smul_kronecker, kronecker_smul]
  have htr : (T * T).trace = 1 := by rw [ht, trace_decoupled, hs]
  refine ⟨R, U, hr, ?_, h₁, ?_, ?_⟩
  · rw [hsq, trace_smul, hs, smul_eq_mul, mul_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  · have h := pairing_contract_left h₂ hT.isHermitian
    rw [htr, Complex.one_re] at h
    exact h
  · rw [amplitude_gram] at hgram
    have h := powers_stormer hu hT (erasedRef_posSemidef V).isHermitian
      (decoupled_posSemidef hσ).isHermitian hgram ht
    rw [erasedRef_trace hV, trace_decoupled, hs, Complex.one_re, one_add_one_eq_two] at h
    change 2 - err V hσ ≤ 2 * pairing (amplitude V) (T * U)
    rw [pairing, conjTranspose_mul, hT.isHermitian.eq, ← Matrix.mul_assoc]
    exact h

/-- Any two prescribed normalized erased states for a common isometric encoder
incur a combined unhalved error depending only on the common survivor dimension
and the logical dimension. -/
theorem purification_bound {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) :
    4 - 2 * Real.sqrt (2 + 2 * (Fintype.card C : ℝ) / Fintype.card I) ≤
      err V hσ + err (other V) hτ := by
  classical
  obtain ⟨R, U, hr, hm, hu, hn, he⟩ := comparison_exists hV hσ hs
  obtain ⟨T, W, ht', hk, hw, hn', he'⟩ := comparison_exists (other_isometry hV) hτ ht
  let X := amplitude V
  let Y := comparison R U
  let Z := exchange (comparison T W)
  have hX : pairing X X = 1 := by
    rw [pairing, show X = _ from rfl, amplitude_gram, erasedRef_trace hV, Complex.one_re]
  have hZ : pairing Z Z ≤ 1 := by
    rw [show Z = _ from rfl, pairing_exchange]
    exact hn'
  have hYZ : 2 * pairing Y Z ≤ 2 * (Fintype.card C : ℝ) / Fintype.card I := by
    have h := cross hu hw hr ht'
    rw [hm, hk] at h
    apply h.trans
    exact le_of_eq (by ring)
  have hsum : pairing (Y + Z) (Y + Z) ≤ 2 + 2 * (Fintype.card C : ℝ) / Fintype.card I := by
    rw [pairing_square_sum]
    linarith only [hn, hZ, hYZ]
  have hb := (pairing_le_sqrt (Y := Y + Z) hX).trans (Real.sqrt_le_sqrt hsum)
  rw [pairing_add] at hb
  have hB : 2 - err (other V) hτ ≤ 2 * pairing X Z := by
    rw [← pairing_exchange X Z, show exchange Z = comparison T W from rfl]
    exact he'
  linarith only [he, hB, hb]

end TDCSG.Physics.SurplusMemory.JointTail

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.MemoryTail
public import Mathlib.Analysis.Matrix.Order

/-!
# Spectral tail tests on erased marginals
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

namespace TDCSG.Physics.SurplusMemory.MemoryTail

variable {E S I X : Type*} [Fintype E] [Fintype S] [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X]

omit [Fintype E] [DecidableEq I] [Fintype X] [DecidableEq X] in
/-- Erased blocks are positive semidefinite before conditioning on the block. -/
theorem erasedBlock_posSemidef (A : Matrix (E × S) I ℂ) (x : X ↪ E) :
    (erasedBlock A x).PosSemidef := by
  exact ((posSemidef_self_mul_conjTranspose _).smul (R := ℂ)
    (show (0 : ℂ) ≤ (Fintype.card I : ℂ)⁻¹ by positivity)).submatrix _

omit [Fintype E] [DecidableEq I] [Fintype X] [DecidableEq X] in
/-- The full erased-reference marginal is positive semidefinite. -/
theorem erasedRef_posSemidef (A : Matrix (E × S) I ℂ) :
    (erasedRef A).PosSemidef :=
  (posSemidef_self_mul_conjTranspose _).smul (R := ℂ)
    (show (0 : ℂ) ≤ (Fintype.card I : ℂ)⁻¹ by positivity)

variable [Nonempty I]

/-- For an isometric encoder, the erased block has rank at most the
number of compatible survivor words. The target can have arbitrary
off-diagonal erased and reference entries. -/
theorem erasedBlock_rank_bound (A : Matrix (E × S) I ℂ) (hA : Aᴴ * A = 1)
    (x : X ↪ E) (U : Finset S) (hU : ∀ e i s, s ∉ U → A (x e, s) i = 0)
    {T : Matrix (X × I) (X × I) ℂ} (hT : T.PosSemidef) :
    (erasedRef A).trace = 1 ∧ (erasedBlock A x).rank ≤ U.card ∧
      max |(erasedBlock A x).trace.re - T.trace.re|
          (2 * spectralTail hT.isHermitian U.card + (erasedBlock A x).trace.re - T.trace.re) ≤
        traceNorm ((erasedBlock_hermitian A x).sub hT.isHermitian) := by
  obtain ⟨ht, hr, _⟩ := uniform_target A hA x U hU (p := 0) le_rfl
  exact ⟨ht, hr, rank_bound (erasedBlock_hermitian A x) hT hr⟩

/-- With equal block masses the trace norm costs at least twice the tail. -/
theorem erasedBlock_two_mul_spectralTail (A : Matrix (E × S) I ℂ) (hA : Aᴴ * A = 1)
    (x : X ↪ E) (U : Finset S) (hU : ∀ e i s, s ∉ U → A (x e, s) i = 0)
    {T : Matrix (X × I) (X × I) ℂ} (hT : T.PosSemidef)
    (ht : (erasedBlock A x).trace = T.trace) :
    2 * spectralTail hT.isHermitian U.card ≤
      traceNorm ((erasedBlock_hermitian A x).sub hT.isHermitian) :=
  two_mul_spectralTail_le_traceNorm (erasedBlock_hermitian A x) hT
    (erasedBlock_rank_bound A hA x U hU hT).2.1 ht

omit [Fintype X] [DecidableEq X] in
/-- A unit-trace target on the full erased-reference marginal costs at
least twice its spectral tail beyond the full survivor dimension. -/
theorem erasedRef_two_mul_spectralTail [DecidableEq E]
    (A : Matrix (E × S) I ℂ) (hA : Aᴴ * A = 1)
    {T : Matrix (E × I) (E × I) ℂ} (hT : T.PosSemidef) (ht : T.trace = 1) :
    2 * spectralTail hT.isHermitian (Fintype.card S) ≤
      traceNorm ((erasedRef_posSemidef A).isHermitian.sub hT.isHermitian) := by
  have hs (e : E) (i : I) (s : S) : s ∉ (univ : Finset S) → A (e, s) i = 0 := by simp
  obtain ⟨hn, hr, _⟩ := uniform_target A hA (Function.Embedding.refl E) univ hs (p := 0) le_rfl
  have he : erasedBlock A (Function.Embedding.refl E) = erasedRef A := rfl
  rw [he, card_univ] at hr
  exact two_mul_spectralTail_le_traceNorm (erasedRef_posSemidef A).isHermitian hT hr
    (hn.trans ht.symm)

/-- The decoupled target with erased state `σ` and a tracial logical reference. -/
def decoupled (σ : Matrix X X ℂ) : Matrix (X × I) (X × I) ℂ :=
  σ ⊗ₖ ((Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ))

omit [Fintype X] [DecidableEq X] in
theorem decoupled_posSemidef {σ : Matrix X X ℂ} (hσ : σ.PosSemidef) :
    (decoupled (I := I) σ).PosSemidef :=
  hσ.kronecker (Matrix.PosSemidef.one.smul (R := ℂ) (by positivity))

omit [DecidableEq X] in
@[simp] theorem trace_decoupled (σ : Matrix X X ℂ) :
    (decoupled (I := I) σ).trace = σ.trace := by
  rw [decoupled, trace_kronecker, trace_smul, trace_one, smul_eq_mul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one]

end TDCSG.Physics.SurplusMemory.MemoryTail

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.Smooth.Field

/-!
# Derivations at transcendental real numbers

For a transcendental real number `R`, lift the identity of the reals to the dual numbers
so that `R` lifts to `R + ε`. The coefficient of `ε` is a derivation taking `R` to one.
Every rational derivation vanishes on real algebraic numbers.
-/

@[expose] public section

namespace TDCSG.Family

open Algebra Polynomial TrivSqZeroExt
open scoped IntermediateField

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem formallySmooth_real_adjoin (R : ℝ) : FormallySmooth ℚ[R] ℝ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ⟮R⟯ ℝ
  have := hs.isAlgebraic_field
  have : FormallySmooth ℚ⟮R⟯ ℝ := .of_algebraicIndependent_of_isSeparable hs.1
  have : FormallySmooth ℚ[R] ℚ⟮R⟯ := .of_isLocalization (nonZeroDivisors _)
  exact .comp _ ℚ⟮R⟯ _

private theorem exists_dual_lift {R : ℝ} (hR : Transcendental ℚ R) :
    ∃ f : ℝ →+* TrivSqZeroExt ℝ ℝ, (∀ x, (f x).fst = x) ∧ (f R).snd = 1 := by
  let u : TrivSqZeroExt ℝ ℝ := (R, 1)
  let e := adjoin.evalOfTranscendental R hR u
  have he : e (R : ℚ[R]) = u := by
    simpa using adjoin.evalOfTranscendental_aeval (p := X) R hR u
  have hfst : (fstHom ℚ ℝ ℝ).comp e = ℚ[R].val := by
    apply AlgHom.adjoin_ext
    intro x hx
    change x = R at hx
    subst x
    change (e (R : ℚ[R])).fst = R
    rw [he]
    rfl
  let := e.toRingHom.toAlgebra
  let π : TrivSqZeroExt ℝ ℝ →ₐ[ℚ[R]] ℝ :=
    { (fstHom ℚ ℝ ℝ).toRingHom with commutes' := fun a ↦ DFunLike.congr_fun hfst a }
  have hπ : Function.Surjective π := fun x ↦ ⟨(x, 0), rfl⟩
  have hker : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℝ ℝ⟩
  have := formallySmooth_real_adjoin R
  let f := FormallySmooth.liftOfSurjective (AlgHom.id ℚ[R] ℝ) π hπ hker
  refine ⟨f.toRingHom, ?_, ?_⟩
  · exact FormallySmooth.liftOfSurjective_apply (AlgHom.id ℚ[R] ℝ) π hπ hker
  have hf : f R = u := (f.commutes (R : ℚ[R])).trans he
  exact congrArg snd hf

/-- A rational derivation of the reals can take any prescribed transcendental number to one. -/
theorem exists_real_derivation {R : ℝ} (hR : ¬ IsAlgebraic ℚ R) :
    ∃ D : Derivation ℚ ℝ ℝ, D R = 1 := by
  obtain ⟨f, hf, hR'⟩ := exists_dual_lift hR
  let D := ((sndHom ℝ ℝ).toAddMonoidHom.comp f.toAddMonoidHom).toRatLinearMap
  refine ⟨Derivation.mk' D ?_, hR'⟩
  intro x y
  change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
  rw [map_mul, snd_mul, hf, hf, op_smul_eq_smul]

/-- Every rational derivation of the reals vanishes on the real algebraic numbers. -/
theorem real_derivation_eq_zero_of_isAlgebraic (D : Derivation ℚ ℝ ℝ) {x : ℝ}
    (hx : IsAlgebraic ℚ x) : D x = 0 := by
  have h := D.map_aeval (minpoly ℚ x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ x))

end TDCSG.Family

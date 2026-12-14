/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polynomial dependence from a linear system

The adjugate gives a homogeneous numerator of degree at most the dimension minus one.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace TDCSG.Continuation.AnalyticPath.BranchDetector

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Matrix

/-- Scalar expressions generated from linear readings by the ring operations. -/
inductive Expression : (E → ℂ) → Prop
  | const (a : ℂ) : Expression (fun _ ↦ a)
  | linear (L : E →ₗ[ℂ] ℂ) : Expression L
  | add {p q : E → ℂ} : Expression p → Expression q → Expression (fun u ↦ p u + q u)
  | mul {p q : E → ℂ} : Expression p → Expression q → Expression (fun u ↦ p u * q u)

namespace Expression

theorem sum {ι : Type*} (s : Finset ι) {p : ι → E → ℂ} (h : ∀ i, Expression (p i)) :
    Expression (fun u ↦ ∑ i ∈ s, p i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E := E) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {ι : Type*} (s : Finset ι) {p : ι → E → ℂ} (h : ∀ i, Expression (p i)) :
    Expression (fun u ↦ ∏ i ∈ s, p i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E := E) 1)
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem comp {p : E → ℂ} (hp : Expression p) {P : E → E}
    (hP : ∀ L : E →ₗ[ℂ] ℂ, Expression (fun u ↦ L (P u))) : Expression (fun u ↦ p (P u)) := by
  induction hp with
  | const a => exact const _
  | linear L => exact hP L
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℂ}

theorem det (h : ∀ i j, Expression (fun u ↦ M u i j)) :
    Expression (fun u ↦ (M u).det) := by
  classical
  simp only [Matrix.det_apply']
  exact sum _ fun σ ↦ (const _).mul (prod _ fun i ↦ h _ _)

theorem adj (h : ∀ i j, Expression (fun u ↦ M u i j)) (i j : ι) :
    Expression (fun u ↦ (M u).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro k l
  by_cases he : k = j
  · simp only [Matrix.updateRow_apply, ite_eq_left he]
    exact const _
  · simp only [Matrix.updateRow_apply, ite_eq_right he]
    exact h _ _

end Expression

variable [FiniteDimensional ℂ E]

/-- Cramer's rule with polynomial and degree information. The matrix at the
marked input is the identity. The formula still holds on singular fibres. -/
theorem adjugate_formula (B : E →ₗ[ℂ] E →ₗ[ℂ] E) {v : E} (hv : B v = LinearMap.id) (q : E) :
    ∃ (D : E → ℂ) (P : E → E),
      Expression D ∧ (∀ L : E →ₗ[ℂ] ℂ, Expression (fun u ↦ L (P u))) ∧
      (∀ (a : ℂ) u, D (a • u) = a ^ Module.finrank ℂ E * D u) ∧
      (∀ (a : ℂ) u, P (a • u) = a ^ (Module.finrank ℂ E - 1) • P u) ∧
      D v = 1 ∧ P v = q ∧ (q = 0 → ∀ u, P u = 0) ∧
      ∀ (u y : E) (r : ℂ), B u y = r • q → D u • y = r • P u := by
  let b := Module.finBasis ℂ E
  let A := (LinearMap.toMatrix b b).toLinearMap.comp B
  let e := b.equivFun
  have ha : A v = 1 := by simp [A, hv, LinearMap.toMatrix_id]
  have he (i j) : Expression (fun u ↦ A u i j) := by
    simp only [A, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.toMatrix_apply]
    exact Expression.linear ((b.coord i).comp (B.flip (b j)))
  refine ⟨fun u ↦ (A u).det, fun u ↦ e.symm ((A u).adjugate *ᵥ e q),
    Expression.det he, ?_, ?_, ?_, by simp [ha], by simp [ha], ?_, ?_⟩
  · intro L
    simp only [e, Module.Basis.equivFun_symm_apply, map_sum, map_smul, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact Expression.sum _ fun i ↦
      (Expression.sum _ fun j ↦ (Expression.adj he i j).mul (.const _)).mul (.const _)
  · intro a u
    simp [map_smul]
  · intro a u
    simp [map_smul, Matrix.adjugate_smul, Matrix.smul_mulVec]
  · rintro rfl u
    simp
  · intro u y r hr
    have hy : A u *ᵥ e y = r • e q := by
      rw [← map_smul, ← hr]
      exact LinearMap.toMatrix_mulVec_repr b b (B u) y
    apply e.injective
    simpa only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, map_smul, LinearEquiv.apply_symm_apply] using
      congrArg (fun w ↦ (A u).adjugate *ᵥ w) hy

end

end TDCSG.Continuation.AnalyticPath.BranchDetector

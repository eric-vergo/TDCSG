/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeLift
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Polarizing a vanishing inner product

A loop carries all scalar readings of a finite-dimensional detector simultaneously.
Polarization itself needs only completeness.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace TDCSG.Continuation.AnalyticPath.BranchDetector

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Complex

variable {x : ℂ} {γ : Path x x} {f g : ℂ → E}

/-- All linear readings of a detector are continued along the same loop. -/
def Along {x : ℂ} (γ : Path x x) (f g : ℂ → E) : Prop :=
  ∀ L : E →ₗ[ℂ] ℂ, Lift γ (L ∘ f) (L ∘ g)

private theorem inner_deriv (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ z in 𝓝 x, ⟪f z, g z⟫_ℂ = 0) : ⟪f x, deriv g x⟫_ℂ = 0 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have hd := (hf.differentiableAt.hasDerivAt.complexToReal_fderiv'.inner ℂ
    hg.differentiableAt.hasDerivAt.complexToReal_fderiv').unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq h)
  have h₁ : ⟪f x, deriv g x⟫_ℂ + ⟪deriv f x, g x⟫_ℂ = 0 := by
    simpa using DFunLike.congr_fun hd 1
  have hi : I * ⟪f x, deriv g x⟫_ℂ + -(I * ⟪deriv f x, g x⟫_ℂ) = 0 := by
    simpa [inner_smul_left, inner_smul_right] using DFunLike.congr_fun hd I
  apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp)
  linear_combination I * h₁ + hi

private theorem inner_jet [CompleteSpace E] (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ z in 𝓝 x, ⟪f z, g z⟫_ℂ = 0) (n : ℕ) :
    iteratedDeriv n (fun z ↦ ⟪f x, g z⟫_ℂ) x = 0 := by
  induction n generalizing g with
  | zero => simpa using h.self_of_nhds
  | succ n ih =>
    have hh : ∀ᶠ z in 𝓝 x, ⟪f z, deriv g z⟫_ℂ = 0 := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt,
        eventually_eventually_nhds.mpr h]
        with z hz hz' he using inner_deriv hz hz' he
    have he : deriv (fun z ↦ ⟪f x, g z⟫_ℂ) =ᶠ[𝓝 x] fun z ↦ ⟪f x, deriv g z⟫_ℂ := by
      filter_upwards [hg.eventually_analyticAt] with z hz
      exact ((innerSL ℂ (f x)).hasFDerivAt.comp_hasDerivAt z
        hz.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq]
    exact ih hg.deriv hh

/-- Fix the left argument and freely vary the right argument near the marked point. -/
theorem polarize [CompleteSpace E] (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ z in 𝓝 x, ⟪f z, g z⟫_ℂ = 0) : ∀ᶠ z in 𝓝 x, ⟪f x, g z⟫_ℂ = 0 := by
  have ha : AnalyticAt ℂ (fun z ↦ ⟪f x, g z⟫_ℂ) x :=
    ((innerSL ℂ (f x)).analyticAt _).comp hg
  exact analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr fun n ↦
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun i _ ↦ inner_jet hf hg h i)

/-- A vanishing scalar germ returns as the zero germ. -/
theorem lift_zero {a b : ℂ → ℂ} (h : Lift γ a b) (ha : ∀ᶠ z in 𝓝 x, a z = 0) :
    ∀ᶠ z in 𝓝 x, b z = 0 := by
  rw [Germ.coe_eq.mpr (show a =ᶠ[𝓝 x] fun _ ↦ 0 from ha)] at h
  exact Germ.coe_eq.mp (h.unique (entire γ (f := fun _ ↦ 0) fun _ ↦ analyticAt_const))

/-- Testing any one finite basis of coordinates already gives all linear readings.
All lifts must use the same path. -/
theorem along_iff_coord {ι : Type*} [Finite ι] (b : Module.Basis ι ℂ E) :
    Along γ f g ↔ ∀ i, Lift γ (b.coord i ∘ f) (b.coord i ∘ g) := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h i ↦ h (b.coord i), ?_⟩
  intro h L
  have hs (s : Finset ι) : Lift γ (fun z ↦ ∑ i ∈ s, b.coord i (f z) * L (b i))
      (fun z ↦ ∑ i ∈ s, b.coord i (g z) * L (b i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact entire γ (f := fun _ ↦ 0) fun _ ↦ analyticAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h i).mul (entire γ (f := fun _ ↦ L (b i)) fun _ ↦ analyticAt_const)).add ih
  have he (u : E) : ∑ i, b.coord i u * L (b i) = L u := by
    simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply] using
      congrArg L (b.sum_repr u)
  simpa only [he, Function.comp_def] using hs Finset.univ

variable [FiniteDimensional ℂ E]

private theorem analytic_readings (ha : ∀ L : E →ₗ[ℂ] ℂ, AnalyticAt ℂ (L ∘ f) x) :
    AnalyticAt ℂ f x := by
  let b := Module.finBasis ℂ E
  have he : f = fun z ↦ ∑ i, (b.coord i ∘ f) z • b i := funext fun z ↦ (b.sum_repr _).symm
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ (ha _).smul analyticAt_const

theorem Along.analytic (h : Along γ f g) : AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x := by
  constructor
  · apply analytic_readings
    intro L
    obtain ⟨_, _, hf, _, he, _, _⟩ := h L
    exact hf.congr (Germ.coe_eq.mp he)
  · apply analytic_readings
    intro L
    obtain ⟨_, _, _, hg, _, he, _⟩ := h L
    exact hg.congr (Germ.coe_eq.mp he)

/-- Two lifts related by even one loop cannot be orthogonal on a neighbourhood. -/
theorem not_orthogonal (h : Along γ f g) (hg : g x ≠ 0) :
    ¬ ∀ᶠ z in 𝓝 x, ⟪g z, f z⟫_ℂ = 0 := by
  intro he
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hz := polarize h.analytic.2 h.analytic.1 he
  exact (inner_self_ne_zero (𝕜 := ℂ)).mpr hg
    (lift_zero (h (innerₛₗ ℂ (g x))) hz).self_of_nhds

end

end TDCSG.Continuation.AnalyticPath.BranchDetector

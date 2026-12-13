/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticHullDensity
public import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Rigidity of analytic invariants above the inner necklace radius

An analytic invariant respects every extension rule in the hull. Every point can
then approach zero by hull translations, so continuity at zero forces constancy.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ}

/-- Constancy for real analytic invariants with values in any real normed space. -/
theorem Invariant.real_analytic_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Invariant n r f) (hn : n = 5 ∨ 7 ≤ n)
    (hr : (Real.cos (π / n))⁻¹ < r) (ha : AnalyticOnNhd ℝ f (openUnion r)) :
    EqOn f (fun _ ↦ f 0) (openUnion r) := by
  have h₁ := one_lt_of_inner_lt (by omega) hr
  have h₀ : (0 : ℂ) ∈ openUnion r := .inl (by simpa [mem_ball, leftCenter] using h₁)
  intro x hx
  have hcl : (0 : ℂ) ∈ closure {z | f z = f x} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨s, hs, ht⟩ := hull_near_zero hn hr hx hε
    exact ⟨x + s, (hf.hull (by omega) ha hs).eq_of_nhds, by simpa using ht⟩
  have hi : f '' {z | f z = f x} ⊆ {f x} := image_subset_iff.mpr fun _ h ↦ h
  have he : f 0 ∈ ({f x} : Set E) := closure_minimal hi isClosed_singleton
    (mem_closure_image (ha _ h₀).continuousAt hcl)
  exact (mem_singleton_iff.mp he).symm

theorem Invariant.holomorphic_constant {f : ℂ → ℂ} (hf : Invariant n r f)
    (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (ha : AnalyticOnNhd ℂ f (openUnion r)) : EqOn f (fun _ ↦ f 0) (openUnion r) :=
  hf.real_analytic_constant hn hr ha.restrictScalars

theorem Invariant.harmonic_constant {f : ℂ → ℝ} (hf : Invariant n r f)
    (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (ha : InnerProductSpace.HarmonicOnNhd f (openUnion r)) :
    EqOn f (fun _ ↦ f 0) (openUnion r) :=
  hf.real_analytic_constant hn hr fun z hz ↦ HarmonicAt.analyticAt (ha z hz)

theorem Invariant.five_holomorphic_constant {f : ℂ → ℂ} (hf : Invariant 5 r f)
    (hr : √5 - 1 < r) (ha : AnalyticOnNhd ℂ f (openUnion r)) :
    EqOn f (fun _ ↦ f 0) (openUnion r) :=
  hf.holomorphic_constant (.inl rfl) (by rwa [necklace_inner_five]) ha

end TDCSG.Continuation

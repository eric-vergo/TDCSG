/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassification
public import TDCSG.Continuation.PeriodicSeriesComparison
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Nonvanishing for the five arithmetic clocks

This downstream comparison uses Mathlib's Dirichlet L-functions. The
converse for arbitrary reciprocal rows would require a separate zero theorem.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

open PeriodicSeries DirichletCharacter

variable {q : ℕ} {c : ℕ → ℝ} {s : ℂ}

theorem PrimitiveSize.character_ne_one [NeZero (2 * q)] (hs : PrimitiveSize q) :
    hs.character ≠ 1 := by
  intro h
  have he := (isPrimitive_def _).mp hs.isPrimitive
  rw [h, conductor_one] at he
  omega

/-- Comparison with the primitive Dirichlet L-function also at one. -/
theorem PrimitiveSize.extension_eq [NeZero (2 * q)] (hs : PrimitiveSize q) (s : ℂ) :
    extension (2 * q) (fun n ↦ (row q n : ℂ)) s = LFunction hs.character s := by
  have h₁ : AnalyticOnNhd ℂ (extension (2 * q) (fun n ↦ (row q n : ℂ))) Set.univ :=
    fun z _ ↦ hs.table.analytic z
  have h₂ : AnalyticOnNhd ℂ (LFunction hs.character) Set.univ :=
    (differentiable_LFunction hs.character_ne_one).differentiableOn.analyticOnNhd isOpen_univ
  refine congrFun (h₁.eq_of_eventuallyEq h₂ (z₀ := 2) ?_) s
  filter_upwards [eventually_ne_nhds (by norm_num : (2 : ℂ) ≠ 1)] with z hz
  simpa only [hs.character_natCast, DirichletCharacter.LFunction] using
    extension_eq_LFunction hs.character hz

theorem PrimitiveSize.extension_ne_zero (h : PrimitiveSize q) (hs : 1 ≤ s.re) :
    extension (2 * q) (fun n ↦ (row q n : ℂ)) s ≠ 0 := by
  have hq := h.table.size
  have : NeZero (2 * q) := ⟨by omega⟩
  rw [h.extension_eq]
  exact LFunction_ne_zero_of_one_le_re h.character (.inl h.character_ne_one) hs

/-- Every coprime-multiplicative reciprocal table has a zero-free continuation
on the closed right half-plane starting at one. -/
theorem ReciprocalTable.extension_ne_zero (ht : ReciprocalTable q c) (hm : CoprimeMul c)
    (hs : 1 ≤ s.re) : extension (2 * q) (fun n ↦ (c n : ℂ)) s ≠ 0 := by
  rcases reciprocal_coprime_iff.mp ⟨ht, hm⟩ with ⟨h, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.extension_ne_zero hs
  · change extension 12 _ s ≠ 0
    rw [twelve_extension]
    refine mul_ne_zero (correction_ne_zero (by linarith)) ?_
    simp only [chi_eq_row]
    exact (show PrimitiveSize 2 from .inl rfl).extension_ne_zero hs

end

end TDCSG.Continuation.ReciprocalGrid

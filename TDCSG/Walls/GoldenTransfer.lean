/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenRegistration

/-!
# The first parallel boundary of the golden zoom

At the first parallel scale, integral doubled traces align with both
opposite source supports. With adjacent trace residues zero and three
there is just one direction with a target tie. The integer depth cut
distinguishes the sides from the two corners that cost an extra turn.
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.Five.GoldenTransfer

open Label GoldenRegistration GoldenCorrelation

/-- At the support height `20√5` both source signs are arithmetically
available in any direction where the shifted target trace is integral. -/
theorem parallel_source {u : ℂ} {r : ZMod 5} (j : Fin 5)
    (h : TraceAt (component u j) r) (e : ℤ) :
    ∃ i a, weight a = 0 ∧ component (internal (endpointLabel i a)) j =
      2 * Real.sqrt 5 * component u j + (e : ℝ) * (20 * Real.sqrt 5) := by
  apply (source_spectrum j _).mpr
  refine ⟨0, ?_⟩
  obtain ⟨m, n, ht, _⟩ := h
  refine ⟨-m + 2 * n - 10 * e, 2 * m + n + 20 * e, ?_, ?_⟩
  · have hs : Real.sqrt 5 = 2 * φ - 1 := by
      unfold Real.goldenRatio
      ring
    have hz : component (internal (basis 0 - basis 0)) j = 0 := by
      simp [component, internal, Lattice.mode]
    rw [hz, ht, hs]
    push_cast
    linear_combination (2 * (n : ℝ)) * Real.goldenRatio_sq
  · push_cast
    have h₅ : (5 : ZMod 5) = 0 := by decide
    linear_combination ((m : ZMod 5) + n + 10 * e) * h₅

/-- The shift with doubled traces zero and one has both parallel source
supports in every direction and target hits exactly at direction zero. -/
theorem first_parallel_boundary :
    ∃ u : ℂ, component u 0 = 0 ∧ component u 1 = 1 ∧
      (∀ j, TraceAt (component u j) 0 ↔ j = 0) ∧
      (∀ j (e : ℤ), ∃ i a, weight a = 0 ∧
        component (internal (endpointLabel i a)) j =
          2 * Real.sqrt 5 * component u j + (e : ℝ) * (20 * Real.sqrt 5)) := by
  let v : ℂ := ⟨0, (2 * zeta.im)⁻¹⟩
  have him : zeta.im ≠ 0 := by
    intro h
    have he := Complex.sq_norm zeta
    rw [norm_zeta, Complex.normSq_apply, re_zeta, h] at he
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
  have h₀ : component v 0 = 0 := by simp [component, v]
  have h₁ : component v 1 = 1 := by
    simp only [component, v, show dir 1 = zeta by simp [dir], Complex.mul_re, Complex.conj_im]
    field_simp [him]
    ring
  have t₀ : TraceAt (component v 0) 0 := ⟨0, 0, by simp [h₀], by simp⟩
  have t₁ : TraceAt (component v 1) 3 := ⟨1, 0, by simp [h₁], by decide⟩
  have ht (j : Fin 5) : TraceAt (component v j) (3 * j.val) := by
    simpa [mul_comm] using progression t₀ t₁ j
  refine ⟨v, h₀, h₁, ?_, fun j e ↦ parallel_source j (ht j) e⟩
  intro j
  constructor
  · intro h
    exact (by decide : ∀ i : Fin 5, (3 * i.val : ZMod 5) = 0 → i = 0) j
      ((ht j).unique h)
  · rintro rfl
    exact t₀

/-- For an integer base depth within one of the real budget, the sign of
the discrepancy determines the extra unit needed before any defect cost. -/
theorem depth_cut {x ε : ℝ} {n : ℤ} (hn : (n : ℝ) = x + ε)
    (hlo : -1 < ε) (hhi : ε < 1) {cost padding : ℕ} :
    n + (cost : ℤ) ≤ ⌊x⌋ + (padding : ℤ) ↔
      cost + (if 0 < ε then 1 else 0) ≤ padding := by
  by_cases he : 0 < ε
  · have hfloor : ⌊x⌋ = n - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    rw [hfloor, ite_eq_left he]
    omega
  · have hfloor : ⌊x⌋ = n := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith
    rw [hfloor, ite_eq_right he]
    omega

end TDCSG.Five.GoldenTransfer

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.JetObstruction
import TDCSG.Continuation.ResidueExamples

/-!
# A sharp one-block test at a colliding pair of values

The two signs of `(z - 1) √z` agree at the base point. The single jump spans
nearby, excluding degree one, and the square gives an equation of degree two.
-/

@[expose] public section

open Filter Topology MvPolynomial TDCSG.Continuation.AnalyticPath

namespace TDCSG.Continuation.JetObstruction

/-- A nonzero equation of degree two, but none of degree at most one. -/
theorem squareRoot_collision :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ f 1 = 0 ∧
      (∀ᶠ z in 𝓝 (1 : ℂ), f z ^ 2 = (z - 1) ^ 2 * z) ∧
      ∀ p : MvPolynomial (Fin 1) (Polynomial ℂ), p.totalDegree ≤ 1 →
        (∀ᶠ z in 𝓝 (1 : ℂ), eval (jet 1 f z)
          (MvPolynomial.map (Polynomial.evalRingHom z) p) = 0) → p = 0 := by
  obtain ⟨γ, h, -, hh, hv, hs, ht, -⟩ := squareRoot_jetTransport
  let u := fun z : ℂ ↦ z - 1
  let f := u * h
  have hu (x : ℂ) : AnalyticAt ℂ u x := analyticAt_id.sub analyticAt_const
  have hf : AnalyticAt ℂ f 1 := (hu _).mul hh
  have hl : Lift γ f (-f) := by
    have hm := (entire γ hu).mul ((lift_iff_jetTransport hh hh.neg).mpr ht)
    rw [Germ.coe_neg, mul_neg, ← Germ.coe_mul] at hm
    exact hm
  refine ⟨f, hf, by simp [f, u], ?_, ?_⟩
  · filter_upwards [hs] with z hz
    simp [f, u, mul_pow, hz]
  intro p hd he
  let D := -f - f
  refine eq_zero_of_jumps p (fun (_ _ : Fin 1) ↦ D) hd hf
    (fun _ _ ↦ hf.neg.sub hf) ?_ ?_ he
  · have hn := hh.continuousAt.eventually_ne (show h 1 ≠ 0 by rw [hv]; exact one_ne_zero)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with z hz hz'
    have hz₁ : z ≠ 1 := hz'
    have hd' : D z ≠ 0 := by
      have hfz : f z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hz₁) hz
      rw [show D z = -2 * f z by simp [D]; ring]
      exact mul_ne_zero (by norm_num) hfz
    intro i
    rw [Set.range_const, Submodule.span_singleton_eq_top_iff]
    intro v
    refine ⟨v 0 / D z, ?_⟩
    funext k
    rw [Subsingleton.elim k 0]
    simpa [jet] using div_mul_cancel₀ (v 0) hd'
  · intro a
    rw [Fin.sum_univ_one]
    cases a 0 with
    | none =>
      refine ⟨γ.trans γ.symm, ?_⟩
      simpa using hl.trans hl.symm
    | some j =>
      refine ⟨γ, ?_⟩
      simpa [D, Germ.coe_sub] using hl

end TDCSG.Continuation.JetObstruction

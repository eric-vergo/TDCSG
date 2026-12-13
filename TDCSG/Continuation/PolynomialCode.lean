/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Finite rational codes for polynomial approximants
-/

@[expose] public section

open Filter Metric Set Topology Polynomial

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

/-- A finite list of real and imaginary rational coefficients in ascending order. -/
abbrev PolyCode := Σ n : ℕ, Fin n → ℚ × ℚ

def gaussian (q : ℚ × ℚ) : ℂ := q.1 + q.2 * Complex.I

def decode (p : PolyCode) : ℂ[X] :=
  ∑ i : Fin p.1, C (gaussian (p.2 i)) * X ^ (i : ℕ)

private theorem dense_gaussian : DenseRange gaussian := by
  let f : ℝ × ℝ → ℂ := fun x ↦ x.1 + x.2 * Complex.I
  have hs : Function.Surjective f := fun z ↦ ⟨(z.re, z.im), z.re_add_im⟩
  have h : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have he : gaussian = f ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) := by
    funext q
    simp [f, gaussian]
  rw [he]
  exact hs.denseRange.comp (h.prodMap h) (by unfold f; fun_prop)

/-- Each complex polynomial can be uniformly approximated on a disk with a finite code. -/
theorem exists_code (p : ℂ[X]) (x : ℂ) (r ε : ℝ) (hε : 0 < ε) :
    ∃ q : PolyCode, ∀ z ∈ ball x r, dist (p.eval z) ((decode q).eval z) < ε := by
  let n := p.natDegree + 1
  let a : Fin n → ℂ := fun i ↦ p.coeff i
  let F (b : Fin n → ℂ) (z : ℂ) := ∑ i : Fin n, b i * z ^ (i : ℕ)
  have he (z : ℂ) : p.eval z = F a z := by
    have h := congrArg (Polynomial.eval z) p.as_sum_range_C_mul_X_pow
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
    exact h.trans (Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * z ^ i) n).symm
  let U := {t : (Fin n → ℂ) × ℂ | dist (F a t.2) (F t.1 t.2) < ε}
  have ho : IsOpen U := isOpen_lt (by unfold F; fun_prop) continuous_const
  have hi : ({a} : Set (Fin n → ℂ)) ×ˢ closedBall x r ⊆ U := by
    rintro ⟨b,z⟩ ⟨hb, _⟩
    obtain rfl : b = a := hb
    exact (dist_self _).trans_lt hε
  obtain ⟨V, W, hv, _, ha, hw, h⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall x r) ho hi
  have hd := DenseRange.piMap (f := fun _ : Fin n ↦ gaussian) (fun _ ↦ dense_gaussian)
  obtain ⟨q, hq⟩ := hd.exists_mem_open hv ⟨a, ha (mem_singleton _)⟩
  refine ⟨⟨n, q⟩, fun z hz ↦ ?_⟩
  rw [he]
  simp only [decode, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact h (mk_mem_prod hq (hw (ball_subset_closedBall hz)))

end

end TDCSG.Continuation.AnalyticPath

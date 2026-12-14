/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealJetMoments
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Real jets of complex Mellin transforms

Project each logarithmic moment along a real linear functional. A polynomial evaluated
on the exponential ray times any positive scalar weight is determined by a finite jet.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Topology

namespace TDCSG.Continuation.RealJet

/-- Conditions for absolute convergence and differentiation on `b < re s`. -/
structure Bounds (g : ℝ → ℂ) (b : ℝ) : Prop where
  continuous : ContinuousOn g (Ioi 0)
  infinity : g =O[atTop] (fun t ↦ Real.exp (-t))
  origin : g =O[𝓝[>] 0] (· ^ (-b))

variable {g : ℝ → ℂ} {b σ : ℝ} {d : ℕ}

/-- The Mellin transform is holomorphic on the whole open half-plane. -/
theorem Bounds.analytic (h : Bounds g b) : AnalyticOnNhd ℂ (mellin g) {s | b < s.re} :=
  DifferentiableOn.analyticOnNhd (fun _ hs ↦
    (mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one
      (h.continuous.locallyIntegrableOn measurableSet_Ioi) (by simpa using h.infinity)
      h.origin hs).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re)

/-- At a real centre, each real component is a logarithmic moment with positive weight. -/
theorem Bounds.project (h : Bounds g b) (hs : b < σ)
    (hj : ∀ j < d, iteratedDeriv j (mellin g) (σ : ℂ) = 0) (L : ℂ →L[ℝ] ℝ) :
    Vanishes d (fun t ↦ t ^ (σ - 1) * L (g t)) := by
  intro j hj'
  have ht : g =O[atTop] (· ^ (-(σ + 1))) :=
    h.infinity.trans (by simpa using
      (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(σ + 1))).isBigO)
  obtain ⟨hi, he⟩ := mellin_moment (s := (σ : ℂ)) h.continuous ht
    (lt_add_one σ) h.origin hs j
  let F (t : ℝ) := (t : ℂ) ^ ((σ : ℂ) - 1) • (Real.log t ^ j • g t)
  change IntegrableOn F (Ioi 0) at hi
  change (∫ t in Ioi 0, F t) = _ at he
  have eq : EqOn (fun t ↦ Real.log t ^ j * (t ^ (σ - 1) * L (g t)))
      (fun t ↦ L (F t)) (Ioi 0) := by
    intro t ht
    dsimp only [F]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
      smul_eq_mul, ← Complex.real_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  exact ⟨(L.integrable_comp hi).congr (ae_restrict_of_forall_mem measurableSet_Ioi eq.symm), by
    rw [setIntegral_congr_fun measurableSet_Ioi eq, L.integral_comp_comm hi, he, hj j hj',
      map_zero]⟩

private theorem real_polynomial (p : ℂ[X]) (L : ℂ →L[ℝ] ℝ) :
    ∃ r : ℝ[X], r.natDegree ≤ p.natDegree ∧ ∀ x : ℝ, r.eval x = L (p.eval x) := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), C (L (p.coeff i)) * X ^ i,
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_le ..).trans ?_, ?_⟩
  · rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  intro x
  rw [eval_finsetSum, eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm (p.coeff _), ← Complex.ofReal_pow,
    ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

/-- Uniqueness for a complex polynomial times a positive weight on the exponential ray.
No phase restriction on the polynomial coefficients is needed. -/
theorem Bounds.unique (h : Bounds g b) (hs : b < σ) {p : ℂ[X]} (hd : p.natDegree < d)
    (hw : ∀ t : ℝ, 0 < t → ∃ w : ℝ, 0 < w ∧ g t = w • p.eval (Real.exp (-t) : ℂ))
    (hj : ∀ j < d, iteratedDeriv j (mellin g) (σ : ℂ) = 0) : p = 0 := by
  have hzero (L : ℂ →L[ℝ] ℝ) (y : ℝ) (hy : 0 < y) :
      L (p.eval (Real.exp (-y) : ℂ)) = 0 := by
    obtain ⟨r, hr, he⟩ := real_polynomial p L
    let f (t : ℝ) := t ^ (σ - 1) * L (g t)
    have hc : ContinuousOn f (Ioi 0) :=
      (continuousOn_id.rpow_const fun _ ht ↦ .inl (mem_Ioi.mp ht).ne').mul
        (L.continuous.comp_continuousOn h.continuous)
    have hm (t : ℝ) (ht : 0 < t) :
        0 ≤ f t * r.eval (Real.exp (-t)) := by
      obtain ⟨w, hw', hwg⟩ := hw t ht
      dsimp only [f]
      rw [he, hwg, map_smul, smul_eq_mul, ← mul_assoc,
        mul_assoc, ← sq]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hw'.le) (sq_nonneg _)
    have hz := sign_test hc (hr.trans_lt hd) hm (h.project hs hj L) y hy
    obtain ⟨w, hw', hwg⟩ := hw y hy
    dsimp only [f] at hz
    rw [he, hwg, map_smul, smul_eq_mul, ← mul_assoc, mul_assoc, ← sq] at hz
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_pos (Real.rpow_pos_of_pos hy _) hw').ne')
  let x (i : Fin d) : ℂ := Real.exp (-((i : ℝ) + 1))
  apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := x)
  · intro i j he
    simp only [x, Complex.ofReal_inj, Real.exp_eq_exp, neg_inj, add_left_inj,
      Nat.cast_inj, Fin.val_inj] at he
    exact he
  · intro i
    exact Complex.ext (hzero Complex.reCLM ((i : ℝ) + 1) (by positivity))
      (hzero Complex.imCLM ((i : ℝ) + 1) (by positivity))
  · simpa using hd

end TDCSG.Continuation.RealJet

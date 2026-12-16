/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinReferenceChannel

/-! # Bell witnesses with the whole failure output -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinReference

variable {I R B : Type} [Fintype I] [Fintype R] [Fintype B]
  {V : Code} {t : Fin 3} {D : Decoder (Fin 2) (Kept t) B}

/-- The normalized Bell input. -/
def pairState : Vec (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0

theorem pairState_norm : ‖pairState‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [EuclideanSpace.norm_sq_eq, pairState, Fintype.sum_prod_type, Fin.sum_univ_two,
    div_pow, Real.sq_sqrt]

theorem pairState_test (V : Code) (D : Decoder (Fin 2) (Kept t) B) :
    (project pairState (recovered V t D (dyad pairState pairState)).1).re = bell V t D := by
  let a : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have ha : a ^ 4 = 1 / 4 := by
    have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hh : a ^ 2 = 1 / 2 := by
      unfold a
      rw [← Complex.ofReal_pow, hs]
      norm_num
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hh]
    norm_num
  have h : project pairState (recovered V t D (dyad pairState pairState)).1 =
      a ^ 4 * (∑ i, ∑ j, ⟪env D (branch V {t}) j j, env D (branch V {t}) i i⟫_ℂ) := by
    simp [project, pairState, recovered, dyad, Fintype.sum_prod_type, Fin.sum_univ_two,
      a, map_ofNat]
    ring
  rw [h, ha, Complex.mul_re, Complex.re_sum]
  simp only [Complex.re_sum]
  rw [← bell_entries]
  norm_num
  ring

private def reflect (x : Vec I) : Op I →ₗ[ℂ] ℂ :=
  (2 : ℂ) • project x - Matrix.traceLinearMap I ℂ ℂ

private theorem reflect_contractive {x : Vec I} (hx : ‖x‖ = 1) : Contractive (reflect x) := by
  intro y z
  let a := ⟪x, y⟫_ℂ
  have he : ‖(2 * a) • x - y‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hx, mul_one, norm_mul, inner_smul_left]
    change _ - 2 * (conj (2 * a) * a).re + _ = _
    rw [map_mul, map_ofNat, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
    norm_num [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
    ring
  have hh := norm_inner_le_norm (𝕜 := ℂ) z ((2 * a) • x - y)
  rw [he, inner_sub_right, inner_smul_right, mul_comm ‖z‖] at hh
  simpa only [reflect, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Matrix.traceLinearMap_apply, project_dyad, trace_dyad, mul_assoc, a] using hh

private theorem kernel_trace (hc : IsCode V) (D : Decoder (Fin 2) (Kept t) B) (i j : Fin 2) :
    (∑ k, ⟪env D (branch V {t}) j k, env D (branch V {t}) i k⟫_ℂ) +
      (∑ r, ∑ e, (D (WithLp.toLp 2 (branch V {t} i e))).fst r *
        conj ((D (WithLp.toLp 2 (branch V {t} j e))).fst r)) = if j = i then 1 else 0 := by
  let x := fun a e ↦ D (WithLp.toLp 2 (branch V {t} a e))
  have h (e) : unitGram V {t} e e j i =
      ⟪(x j e).fst, (x i e).fst⟫_ℂ + ⟪(x j e).snd, (x i e).snd⟫_ℂ := by
    change _ = ⟪x j e, x i e⟫_ℂ
    simp [unitGram, TDCSG.Physics.Code.overlap, x, D.inner_map_map,
      PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [← hc j i, ← sum_unitGram V {t}, add_comm]
  simp only [h, Finset.sum_add_distrib, env, PiLp.inner_apply,
    Fintype.sum_prod_type, RCLike.inner_apply]
  congr 1 <;> rw [Finset.sum_comm]

private theorem block_trace {K : Type} [Fintype K] (X : Op (Fin 2 × R))
    (a : Fin 2 → Fin 2 → K → ℂ) :
    (∑ p : K × R, ∑ i, ∑ j, X (i, p.2) (j, p.2) * a i j p.1) =
      ∑ r, ∑ i, ∑ j, X (i, r) (j, r) * ∑ k, a i j k := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem recovered_trace (hc : IsCode V) (D : Decoder (Fin 2) (Kept t) B)
    (X : Op (Fin 2 × R)) :
    (recovered V t D X).1.trace + (recovered V t D X).2.trace = X.trace := by
  simp only [recovered, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [block_trace X (fun i j k ↦ ⟪env D (branch V {t}) j k, env D (branch V {t}) i k⟫_ℂ),
    block_trace X (fun i j r ↦ ∑ e, (D (WithLp.toLp 2 (branch V {t} i e))).fst r *
      conj ((D (WithLp.toLp 2 (branch V {t} j e))).fst r)),
    Fintype.sum_prod_type, Finset.sum_comm (f := fun i r ↦ X (i, r) (i, r))]
  simp only [← Finset.sum_add_distrib, ← mul_add, kernel_trace hc D]
  simp [mul_ite]

theorem Fidelity.bell_bound {q : ℝ} (h : Fidelity V t D q) : q ≤ bell V t D := by
  rw [← pairState_test]
  exact h _ pairState pairState_norm

theorem Gap.bell_bound {d : ℝ} (h : Gap V t D d) : 1 - bell V t D ≤ d := by
  have hh := h _ _ (pure_state pairState_norm) _ 0 (project_effect pairState_norm)
    (fun y ↦ ⟨le_rfl, sq_nonneg ‖y‖⟩)
  simp only [Prod.fst_sub, ideal, map_sub, project_self pairState_norm, LinearMap.zero_apply,
    add_zero, Complex.sub_re, Complex.one_re, pairState_test] at hh
  exact (le_abs_self _).trans hh

theorem Diamond.bell_bound {d : ℝ} (h : Diamond V t D d) (hc : IsCode V) :
    2 * (1 - bell V t D) ≤ d := by
  have hh := h _ _ (pure_traceBall pairState_norm) _ (-Matrix.traceLinearMap _ ℂ ℂ)
    (reflect_contractive pairState_norm) (fun x y ↦ by
      rw [LinearMap.neg_apply, norm_neg, Matrix.traceLinearMap_apply, trace_dyad, mul_comm]
      exact norm_inner_le_norm y x)
  have hu := (Complex.re_le_norm _).trans hh
  simp only [reflect, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub, ideal, map_sub, project_self pairState_norm,
    LinearMap.neg_apply, Matrix.traceLinearMap_apply, Matrix.trace_zero, trace_dyad,
    inner_self_eq_norm_sq_to_K, pairState_norm, RCLike.ofReal_one, one_pow] at hu
  have ht := congrArg Complex.re (recovered_trace hc D (dyad pairState pairState))
  rw [trace_dyad, inner_self_eq_norm_sq_to_K, pairState_norm] at ht
  norm_num [pairState_test] at hu ht
  linarith

end TDCSG.Tiling.SpinReference

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinFlipDensity

/-! # Bell projection for arbitrary decoders on the surviving pair -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

variable {R B : Type} [Fintype R] [Fintype B]

private abbrev Output (R B : Type) [Fintype R] [Fintype B] :=
  WithLp 2 (EuclideanSpace ℂ R × EuclideanSpace ℂ (Fin 2 × B))

private def take (i : Fin 2) (x : Output R B) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b ↦ x.snd (i, b)

private def put (i : Fin 2) (y : EuclideanSpace ℂ B) : Output R B :=
  WithLp.toLp 2 (0, WithLp.toLp 2 fun p ↦ if p.1 = i then y p.2 else 0)

private theorem put_inner (x : Output R B) (i : Fin 2) (y : EuclideanSpace ℂ B) :
    ⟪x, put i y⟫_ℂ = ⟪take i x, y⟫_ℂ := by
  change ⟪x.fst, 0⟫_ℂ + ⟪x.snd, (put (R := R) i y).snd⟫_ℂ = _
  simp [put, take, PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply]

private theorem put_put (i j : Fin 2) (x y : EuclideanSpace ℂ B) :
    ⟪put (R := R) i x, put j y⟫_ℂ = if i = j then ⟪x, y⟫_ℂ else 0 := by
  rw [put_inner]
  by_cases h : i = j
  · subst i
    simp [put, take]
  simp [put, take, h, Ne.symm h, PiLp.inner_apply, RCLike.inner_apply]

private def projection (X : Index → Output R B) (a : Bool) : EuclideanSpace ℂ B :=
  take 0 (X (0, a)) + take 1 (X (1, a))

private def ideal (X : Index → Output R B) (p : Index) : Output R B :=
  put p.1 (projection X p.2)

private theorem scalar (X : Index → Output R B) :
    doubled (ideal X) (ideal X) =
      ((∑ a, ‖projection X a‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix Index Index ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [doubled, Matrix.of_apply, ideal, flip, sign, put_put,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_bool]
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, add_comm]

private theorem trace_re {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X Y : Index → H) :
    (doubled X Y).trace.re = 2 * ∑ a, ∑ i, (⟪X (i, a), Y (i, a)⟫_ℂ).re := by
  norm_num [doubled, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    flip, sign, -inner_conj_symm]
  ring

private theorem ideal_overlap (X : Index → Output R B) :
    (doubled X (ideal X)).trace.re = 2 * ∑ a, ‖projection X a‖ ^ 2 := by
  rw [trace_re]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_two, ← Complex.add_re]
  simp only [ideal, put_inner, ← inner_add_left]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private def lostEquiv (t : Fin 3) : Bool ≃ (({t} : Finset (Fin 3)) → Bool) where
  toFun b _ := b
  invFun e := e ⟨t, by simp⟩
  left_inv _ := rfl
  right_inv e := funext fun j ↦ congrArg e (Subtype.ext (Finset.mem_singleton.mp j.property).symm)

variable (V : Fin 2 → Word 3 → ℂ) (t : Fin 3)
  (D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) B)

private def decoded (p : Index) : Output ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) B :=
  D (WithLp.toLp 2 (branch V {t} p.1 (fun _ ↦ p.2)))

private theorem decoded_gram : HasGram (decoded V t D) V t := by
  intro i j a b
  simp [decoded, D.inner_map_map, gram, unitGram, overlap, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm]

private theorem projection_sum :
    ∑ a, ‖projection (decoded V t D) a‖ ^ 2 =
      ‖env D (branch V {t}) 0 0 + env D (branch V {t}) 1 1‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type, ← (lostEquiv t).sum_comp]
  rfl

/-- Decoding may depend on the site. Leakage determines a second moment
independent of the environment dimension. -/
theorem decoder_bound (hc : IsCode V) :
    ∃ x : Index → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 2 ∧
      4 * (∑ i, x i ^ 2) = 4 + 8 * leak V t ∧
      2 * (4 * bell V t D) ≤ Real.sqrt 2 * (∑ i, Real.sqrt (x i)) *
        ‖env D (branch V {t}) 0 0 + env D (branch V {t}) 1 1‖ := by
  let X := decoded V t D
  have hx : HasGram X V t := decoded_gram V t D
  have hs := scalar X
  rw [projection_sum, Complex.ofReal_pow] at hs
  have h := spectral_bound X (ideal X) _ (norm_nonneg _) hs (hx.trace hc)
  rw [hx.purity hc] at h
  simp only [ideal_overlap, X, projection_sum] at h
  simpa only [bell, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using h

end TDCSG.Tiling.SpinFlip

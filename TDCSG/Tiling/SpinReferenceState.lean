/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinReferenceConverse
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Density matrices and positivity with both sectors retained -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinReference

open scoped ComplexOrder Matrix

variable {I R B : Type} [Fintype I] [Finite R] [Fintype B]

private theorem trace_sum_dyad {J : Type} [Fintype J] (x : J → Vec I) :
    (∑ j, dyad (x j) (x j)).trace = ((∑ j, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace_sum, trace_dyad, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_sum, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]

theorem state_iff {X : Op I} : State X ↔ X.PosSemidef ∧ X.trace = 1 := by
  constructor
  · rintro ⟨J, _, x, hs, rfl⟩
    refine ⟨Matrix.posSemidef_sum _ fun j _ ↦ ?_, by rw [trace_sum_dyad, hs, Complex.ofReal_one]⟩
    exact Matrix.posSemidef_vecMulVec_self_star (x j).ofLp
  rintro ⟨hp, ht⟩
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  let x : Fin m → Vec I := fun j ↦ WithLp.toLp 2 (v j)
  have he : X = ∑ j, dyad (x j) (x j) := hv
  refine ⟨Fin m, inferInstance, x, ?_, he⟩
  rw [he, trace_sum_dyad, ← Complex.ofReal_one] at ht
  exact Complex.ofReal_injective ht

theorem State.traceBall {X : Op I} (h : State X) : TraceBall X := by
  obtain ⟨J, _, x, hs, rfl⟩ := h
  intro f hf
  rw [map_sum, ← hs]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun j _ ↦ by simpa only [pow_two] using hf (x j) (x j)

private theorem block_pos {K E : Type} [Fintype E] (a : Fin 2 → K → E → ℂ)
    {X : Op (Fin 2 × R)} (hx : X.PosSemidef) :
    (Matrix.of fun p q : K × R ↦ ∑ i, ∑ j, X (i, p.2) (j, q.2) *
      ∑ e, a i p.1 e * conj (a j q.1 e)).PosSemidef := by
  classical
  let := Fintype.ofFinite R
  let A (e : E) : Matrix (K × R) (Fin 2 × R) ℂ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then a q.1 p.1 e else 0
  suffices hh : (Matrix.of fun p q : K × R ↦ ∑ i, ∑ j, X (i, p.2) (j, q.2) *
      ∑ e, a i p.1 e * conj (a j q.1 e)) = ∑ e, A e * X * (A e)ᴴ by
    rw [hh]
    exact Matrix.posSemidef_sum _ fun e _ ↦ hx.mul_mul_conjTranspose_same _
  ext ⟨k, r⟩ ⟨l, s⟩
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, A, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  simp [mul_assoc, mul_left_comm]

theorem recovered_pos {V : Code} {t : Fin 3} (D : Decoder (Fin 2) (Kept t) B)
    {X : Op (Fin 2 × R)} (hx : X.PosSemidef) :
    (recovered V t D X).1.PosSemidef ∧ (recovered V t D X).2.PosSemidef := by
  constructor
  · simp only [recovered, PiLp.inner_apply, RCLike.inner_apply]
    exact block_pos (fun i k e ↦ env D (branch V {t}) i k e) hx
  exact block_pos (fun i k e ↦ (D (WithLp.toLp 2 (branch V {t} i e))).fst k) hx

end TDCSG.Tiling.SpinReference

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerOptimumBasic
import Mathlib.Tactic

/-! # Contraction of decoded traces on a logical projection -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate ZoomDecoder PairedLoss

variable {I Z D Y : Type*} [Fintype I] [Fintype Z] [Fintype D] [Fintype Y] [DecidableEq Y]

private theorem trace_mul_bound (A P : Matrix I I ℂ) :
    ‖(A * P).trace‖ ^ 2 ≤ matrixWeight A * matrixWeight P := by
  let f (p : I × I) := A p.1 p.2
  let g (p : I × I) := P p.2 p.1
  have he : (A * P).trace = ∑ p, f p * g p := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    rfl
  rw [he]
  calc
    _ ≤ (∑ p, ‖f p‖ * ‖g p‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun p ↦ f p * g p)
    _ ≤ (∑ p, ‖f p‖ ^ 2) * (∑ p, ‖g p‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      rfl

variable (d : D → Matrix I (Z × Y) ℂ)

/-- Traces of all joint decoder outputs on one unweighted receiver matrix. -/
def traces (B : Matrix Y I ℂ) : EuclideanSpace ℂ Z →ₗ[ℂ] EuclideanSpace ℂ D where
  toFun x := WithLp.toLp 2 fun i ↦ (blocks d x.ofLp B i).trace
  map_add' x y := by
    have he : tag Y (x + y).ofLp = tag Y x.ofLp + tag Y y.ofLp := by
      ext i j
      by_cases h : i.2 = j <;> simp [tag, h]
    ext i
    simp only [PiLp.add_apply, blocks, he, Matrix.mul_add, Matrix.add_mul,
      trace_add]
  map_smul' c x := by
    have he : tag Y (c • x).ofLp = c • tag Y x.ofLp := by
      ext i j
      by_cases h : i.2 = j <;> simp [tag, h]
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, blocks, he,
      Matrix.mul_smul, Matrix.smul_mul, trace_smul]

theorem traces_sq (B : Matrix Y I ℂ) (x : EuclideanSpace ℂ Z) :
    ‖traces d B x‖ ^ 2 = ∑ i, ‖(blocks d x.ofLp B i).trace‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

variable [DecidableEq Z] [DecidableEq I]

/-- Completeness forces the trace vector on a projection of trace n to have
operator norm at most n, including leakage between logical modes. -/
theorem traces_le (hd : ∑ i, (d i)ᴴ * d i = 1) (S : Matrix Y I ℂ) (hS : Sᴴ * S = 1)
    (P : Matrix I I ℂ) (hp : Pᴴ * P = P) (x : EuclideanSpace ℂ Z) :
    ‖traces d (S * P) x‖ ≤ P.trace.re * ‖x‖ := by
  have hpp : P * P = P := by
    have hs := congrArg conjTranspose hp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hp] at hs
    rwa [← hs] at hp
  have hw : matrixWeight P = P.trace.re := by rw [weight_eq, hp]
  let T := blocks d x.ofLp (S * P)
  have ht (i : D) : ‖(T i).trace‖ ^ 2 ≤ matrixWeight (T i) * P.trace.re := by
    have he : T i * P = T i := by simp only [T, blocks, Matrix.mul_assoc, hpp]
    simpa only [he, hw] using trace_mul_bound (T i) P
  have he : (S * P)ᴴ * (S * P) = P := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Sᴴ, hS, Matrix.mul_one, hp]
  have hg : matrixWeight (stack T) = ‖x‖ ^ 2 * P.trace.re := by
    rw [weight_eq, blocks_gram d hd, he, ← inner_coords, inner_self_eq_norm_sq_to_K,
      trace_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hn : 0 ≤ P.trace.re := hw ▸ weight_nonneg P
  apply le_of_sq_le_sq _ (by positivity)
  rw [traces_sq]
  refine (Finset.sum_le_sum (fun i _ ↦ ht i)).trans ?_
  rw [← Finset.sum_mul, ← weight_stack, hg]
  exact le_of_eq (by ring)

end TDCSG.Physics.MarkerOptimum

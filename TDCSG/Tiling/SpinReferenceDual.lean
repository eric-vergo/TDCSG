/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinReferenceBasic

/-! # Dual trace ball in matrix form -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinReference

variable {I : Type} [Fintype I]

/-- Bilinear trace pairing. -/
def pairing (W : Op I) : Op I →ₗ[ℂ] ℂ where
  toFun X := (X * W).trace
  map_add' _ _ := by rw [add_mul, Matrix.trace_add]
  map_smul' _ _ := by simp only [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

theorem exists_pairing (f : Op I →ₗ[ℂ] ℂ) : ∃ W, f = pairing W := by
  classical
  let W : Op I := Matrix.of fun i j ↦ f (Matrix.single j i 1)
  refine ⟨W, LinearMap.ext fun X ↦ ?_⟩
  have he (i j : I) (a : ℂ) : f (Matrix.single i j a) = pairing W (Matrix.single i j a) := by
    change _ = (Matrix.single i j a * W).trace
    rw [Matrix.trace_single_mul]
    change _ = a • f (Matrix.single i j 1)
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, he]

/-- Action of a matrix on Euclidean coordinates. -/
def applyOp (W : Op I) (x : Vec I) : Vec I := WithLp.toLp 2 (W.mulVec x.ofLp)

theorem pairing_dyad (W : Op I) (x y : Vec I) :
    pairing W (dyad x y) = ⟪y, applyOp W x⟫_ℂ := by
  change (dyad x y * W).trace = _
  rw [Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, dyad, applyOp, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The dyad test on a trace functional is precisely the operator contraction test. -/
theorem contractive_pairing_iff (W : Op I) :
    Contractive (pairing W) ↔ ∀ x : Vec I, ‖applyOp W x‖ ≤ ‖x‖ := by
  constructor
  · intro h x
    have hs := h x (applyOp W x)
    rw [pairing_dyad, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_two] at hs
    rcases (norm_nonneg (applyOp W x)).eq_or_lt with he | he
    · exact he ▸ norm_nonneg x
    exact (mul_le_mul_iff_left₀ he).mp hs
  intro h x y
  rw [pairing_dyad, mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))

/-- The unit ball for the trace norm dual to the spectral norm. -/
theorem traceBall_iff {X : Op I} :
    TraceBall X ↔ ∀ W : Op I, (∀ x : Vec I, ‖applyOp W x‖ ≤ ‖x‖) → ‖(X * W).trace‖ ≤ 1 := by
  constructor
  · exact fun h W hw ↦ h (pairing W) ((contractive_pairing_iff W).mpr hw)
  intro h f hf
  obtain ⟨W, rfl⟩ := exists_pairing f
  exact h W ((contractive_pairing_iff W).mp hf)

/-- The real part of the quadratic form tests both probability bounds. -/
theorem effect_pairing_iff (W : Op I) :
    Effect (pairing W) ↔ ∀ x : Vec I, (⟪x, applyOp W x⟫_ℂ).re ∈ Set.Icc 0 (‖x‖ ^ 2) := by
  simp only [Effect, pairing_dyad]

end TDCSG.Tiling.SpinReference

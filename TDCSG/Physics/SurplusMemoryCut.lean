/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ApproximateOrbit
import Mathlib.Tactic

/-!
# Two cuts and one reference

A two-decoder inequality uses vectors obtained by projection. For the
construction the two factors are the reference mass and the purity of
the projected survivor marginal, without any uniformity hypothesis.
-/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace TDCSG.Physics.SurplusMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two unnormalized target projections and the slice overlap estimate imply
the sharp two-decoder bound. Zero target probability is allowed. -/
theorem two_cut (x u v : E) (hx : ‖x‖ = 1) (hu : (inner ℂ x u).re = ‖u‖ ^ 2)
    (hv : (inner ℂ x v).re = ‖v‖ ^ 2) {K d : ℝ} (hK : 0 < K) (hd : 0 ≤ d)
    (hc : ‖inner ℂ u v‖ * K ≤ ‖u‖ * ‖v‖ * d) :
    (‖u‖ ^ 2 + ‖v‖ ^ 2 - 1) * K ≤ d := by
  have hs := (Complex.re_le_norm (inner ℂ x (u + v))).trans (norm_inner_le_norm _ _)
  rw [inner_add_right, Complex.add_re, hu, hv, hx, one_mul] at hs
  have hn := pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) hs 2
  rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex] at hn
  rcases le_or_gt (‖u‖ ^ 2 + ‖v‖ ^ 2) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le).trans hd
  apply le_of_mul_le_mul_left _ h
  have hi := mul_le_mul_of_nonneg_right (Complex.re_le_norm (inner ℂ u v)) hK.le
  linarith only [mul_le_mul_of_nonneg_right hn hK.le, hi, hc,
    mul_nonneg (sq_nonneg (‖u‖ - ‖v‖)) hd]

variable {A B P R I : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype R] [Fintype I]

/-- Squared Hilbert–Schmidt norm in finite coordinates. -/
def mass (M : Matrix A B ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

private theorem mass_trace (M : Matrix A B ℂ) :
    (mass M : ℂ) = (Mᴴ * M).trace := by
  rw [mass, Finset.sum_comm]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply, starRingEnd_apply, ← Complex.conj_mul']

/-- Cross terms after tracing the survivor are controlled by the survivor
purity. The matrices may be restrictions of columns to an arbitrary test. -/
theorem cross_purity (M : P → Matrix A B ℂ) :
    ∑ i, ∑ j, mass (M i * (M j)ᴴ) = mass (∑ i, (M i)ᴴ * M i) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, mass_trace, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (M j), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ ((M j)ᴴ), Matrix.mul_assoc _ ((M i)ᴴ), Matrix.trace_mul_comm]

/-- Coefficient of a pair of encoder entries in the erased plus reference output. -/
def coefficient (M : P → Matrix A B ℂ) (u : I → R → ℂ)
    (z w : P × I) (x y : R × A) : ℂ :=
  u z.2 x.1 * conj (u w.2 y.1) * (M z.1 * (M w.1)ᴴ) x.2 y.2

omit [Fintype P] [Fintype I] in
private theorem coefficient_mass (M : P → Matrix A B ℂ) (u : I → R → ℂ) (z w : P × I) :
    ∑ x, ∑ y, ‖coefficient M u z w x y‖ ^ 2 =
      (∑ r, ‖u z.2 r‖ ^ 2) * (∑ r, ‖u w.2 r‖ ^ 2) * mass (M z.1 * (M w.1)ᴴ) := by
  rw [Finset.sum_mul_sum]
  simp only [coefficient, Fintype.sum_prod_type, norm_mul, Complex.norm_conj, mul_pow,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [mass, Finset.mul_sum]

/-- Arbitrary coherent inputs, including all off-diagonal reference matrix entries. -/
theorem reference_mass (M : P → Matrix A B ℂ) (u : I → R → ℂ) :
    ∑ z, ∑ w, ∑ x, ∑ y, ‖coefficient M u z w x y‖ ^ 2 =
      (∑ i, ∑ x, ‖u i x‖ ^ 2) ^ 2 * mass (∑ p, (M p)ᴴ * M p) := by
  simp_rw [coefficient_mass, Fintype.sum_prod_type, ← cross_purity]
  rw [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Finset.sum_mul]

end TDCSG.Physics.SurplusMemory

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRate
import Mathlib.Tactic

/-! # Weighted pure markers and sharp polarization -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate

variable {Z : Type*} [Fintype Z]

/-- Difference of optimal success and error probabilities for binary marker readout. -/
def bias (a : Bool → ℂ) (v : Bool → Z → ℂ) : ℝ :=
  Real.sqrt (1 - 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap v ^ 2)

theorem inner_coords (x y : EuclideanSpace ℂ Z) :
    ⟪x, y⟫_ℂ = ∑ z, conj (x z) * y z := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem phase (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨conj z / ‖z‖, by simp [hn], ?_⟩
  rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]

/-- Put the weighted markers in phase, without excluding zero priors or orthogonal rays. -/
theorem aligned (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    ∃ c : Bool → ℂ,
      let x : EuclideanSpace ℂ Z := c false • WithLp.toLp 2 (v false)
      let y : EuclideanSpace ℂ Z := c true • WithLp.toLp 2 (v true)
      (∀ r, ‖c r‖ = ‖a r‖) ∧ ‖x‖ ^ 2 = ‖a false‖ ^ 2 ∧
        ‖y‖ ^ 2 = ‖a true‖ ^ 2 ∧ ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ ∧
        ‖x + y‖ * ‖x - y‖ = bias a v := by
  obtain ⟨u, hu, he⟩ := phase (∑ z, conj (v false z) * v true z)
  let c (r : Bool) : ℂ := if r then (‖a true‖ : ℂ) * u else ‖a false‖
  have hc (r : Bool) : ‖c r‖ = ‖a r‖ := by cases r <;> simp [c, hu]
  let f (r : Bool) : EuclideanSpace ℂ Z := WithLp.toLp 2 (v r)
  have hf (r : Bool) : ‖f r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum,
      Complex.ofReal_re, Complex.one_re] using congrArg Complex.re (hv r)
  have h (r : Bool) : ‖c r • f r‖ ^ 2 = ‖a r‖ ^ 2 := by
    rw [norm_smul, mul_pow, hf, hc, mul_one]
  have hxy : ⟪c false • f false, c true • f true⟫_ℂ =
      (↑(‖a false‖ * ‖a true‖ * overlap v) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_coords]
    simp only [f, c, Bool.false_eq_true, ite_false, ite_true, Complex.conj_ofReal,
      Complex.ofReal_mul, mul_assoc, he, overlap]
  refine ⟨c, hc, h false, h true, ?_, ?_⟩
  · change ⟪c false • f false, c true • f true⟫_ℂ = ⟪c true • f true, c false • f false⟫_ℂ
    rw [← inner_conj_symm (c true • f true) (c false • f false), hxy, Complex.conj_ofReal]
  · change ‖c false • f false + c true • f true‖ * ‖c false • f false - c true • f true‖ = _
    rw [← Real.sqrt_sq (x := ‖c false • f false + c true • f true‖ *
      ‖c false • f false - c true • f true‖) (by positivity), mul_pow,
      norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
      hxy, h, h, RCLike.re_to_complex, Complex.ofReal_re, bias]
    congr 1
    linear_combination (‖a true‖ ^ 2 + ‖a false‖ ^ 2 + 1) * prob_sum a ha

section Polarization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Bound a signed difference of cross terms by applying Cauchy–Schwarz twice. -/
theorem polarized (W T : E →ₗ[ℂ] F) {m n : ℝ}
    (hw : ∀ x, ‖W x‖ ≤ m * ‖x‖) (ht : ∀ x, ‖T x‖ ≤ n * ‖x‖) (x y : E) :
    (⟪W x, T x⟫_ℂ).re - (⟪W y, T y⟫_ℂ).re ≤ m * n * (‖x + y‖ * ‖x - y‖) := by
  have h (u v : E) : (⟪W u, T v⟫_ℂ).re ≤ m * ‖u‖ * (n * ‖v‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hw u) (ht v) (norm_nonneg _) ((norm_nonneg _).trans (hw u))))
  have hb := add_le_add (h (x + y) (x - y)) (h (x - y) (x + y))
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    Complex.add_re, Complex.sub_re] at hb
  linarith only [hb]

/-- The signed two-route score for two sums of contractions. -/
theorem signed_score (W T : E →ₗ[ℂ] F) {m n : ℝ}
    (hw : ∀ x, ‖W x‖ ≤ m * ‖x‖) (ht : ∀ x, ‖T x‖ ≤ n * ‖x‖) (x y : E) :
    ‖W x + T x‖ ^ 2 + ‖W y - T y‖ ^ 2 ≤
      (m ^ 2 + n ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * m * n * (‖x + y‖ * ‖x - y‖) := by
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, RCLike.re_to_complex]
  linarith only [polarized W T hw ht x y, pow_le_pow_left₀ (norm_nonneg _) (hw x) 2,
    pow_le_pow_left₀ (norm_nonneg _) (ht x) 2, pow_le_pow_left₀ (norm_nonneg _) (hw y) 2,
    pow_le_pow_left₀ (norm_nonneg _) (ht y) 2]

end Polarization

end TDCSG.Physics.MarkerOptimum

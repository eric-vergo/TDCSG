/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerOptimumBasic
import Mathlib.Tactic

/-! # An attaining two-route test on the whole marker register -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate

section Bisector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem inner_diff (w x y : E) :
    ‖⟪w, x⟫_ℂ‖ ^ 2 - ‖⟪w, y⟫_ℂ‖ ^ 2 =
      (conj ⟪w, x + y⟫_ℂ * ⟪w, x - y⟫_ℂ).re := by
  simp only [inner_add_right, inner_sub_right, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The normalized bisector realizes the sharp real cross term on a ray.
When either vector vanishes, any unit vector gives equality. -/
private theorem bisector (u z f : E) (hf : ‖f‖ = 1) {d : ℝ} (hd : 0 ≤ d)
    (hu : ⟪u, z⟫_ℂ = (d : ℂ)) :
    ∃ w : E, ‖w‖ = 1 ∧
      2 * (conj ⟪w, u⟫_ℂ * ⟪w, z⟫_ℂ).re = ‖u‖ * ‖z‖ + d := by
  by_cases h : ‖u‖ * ‖z‖ = 0
  · rcases mul_eq_zero.mp h with h | h
    · rw [norm_eq_zero.mp h, inner_zero_left] at hu
      exact ⟨f, hf, by simp [norm_eq_zero.mp h, show d = 0 by exact_mod_cast hu.symm]⟩
    · rw [norm_eq_zero.mp h, inner_zero_right] at hu
      exact ⟨f, hf, by simp [norm_eq_zero.mp h, show d = 0 by exact_mod_cast hu.symm]⟩
  let w : E := (‖z‖ : ℂ) • u + (‖u‖ : ℂ) • z
  have hz : ⟪z, u⟫_ℂ = (d : ℂ) := by rw [← inner_conj_symm, hu, Complex.conj_ofReal]
  have hw₀ : ⟪w, u⟫_ℂ = ↑(‖u‖ * (‖u‖ * ‖z‖ + d)) := by
    simp only [w, inner_add_left, inner_smul_left, Complex.conj_ofReal, hz,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul,
      Complex.ofReal_add]
    ring
  have hw₁ : ⟪w, z⟫_ℂ = ↑(‖z‖ * (‖u‖ * ‖z‖ + d)) := by
    simp only [w, inner_add_left, inner_smul_left, Complex.conj_ofReal, hu,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul,
      Complex.ofReal_add]
    ring
  have hw : ‖w‖ ^ 2 = 2 * (‖u‖ * ‖z‖) * (‖u‖ * ‖z‖ + d) := by
    have he : ⟪w, w⟫_ℂ = (‖z‖ : ℂ) * ⟪w, u⟫_ℂ + (‖u‖ : ℂ) * ⟪w, z⟫_ℂ := by
      conv_lhs => rhs; unfold w
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hw₀, hw₁, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at he
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, he]
    push_cast
    ring
  have hp : 0 < ‖u‖ * ‖z‖ := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hn : ‖w‖ ≠ 0 := by
    have hh : 0 < ‖w‖ ^ 2 := by rw [hw]; positivity
    exact fun h ↦ by simp [h] at hh
  refine ⟨(‖w‖ : ℂ)⁻¹ • w, by simp [norm_smul, hn], ?_⟩
  rw [inner_smul_left, inner_smul_left, hw₀, hw₁]
  simp only [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  field_simp
  rw [hw]
  ring

/-- The first vector has the larger prior. The hit on the bisector guesses
that route even when the two weighted vectors are linearly dependent. -/
theorem ray_advantage (x y f : E) (hf : ‖f‖ = 1)
    (hxy : ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ) (h : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ w : E, ‖w‖ = 1 ∧
      2 * (‖⟪w, x⟫_ℂ‖ ^ 2 - ‖⟪w, y⟫_ℂ‖ ^ 2) =
        ‖x + y‖ * ‖x - y‖ + (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  have he : ⟪x + y, x - y⟫_ℂ = ↑(‖x‖ ^ 2 - ‖y‖ ^ 2) := by
    simp only [inner_add_left, inner_sub_right, hxy, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  obtain ⟨w, hw, h⟩ := bisector _ _ f hf (sub_nonneg.mpr h) he
  exact ⟨w, hw, by rwa [inner_diff]⟩

end Bisector

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A single ray test with a binary guess achieves the pure-marker discrimination
formula. The frame resolves the identity on all of the marker space. -/
theorem optimal_ray (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    ∃ (w : Z → ℂ) (t : Bool), (∑ z, conj (w z) * w z = 1) ∧
      ∑ r, ‖a r‖ ^ 2 * miss (ray w) (guess t) v r = (1 - bias a v) / 2 := by
  obtain ⟨c, hc, hx, hy, hs, he⟩ := aligned a ha v hv
  let f (r : Bool) : EuclideanSpace ℂ Z := WithLp.toLp 2 (v r)
  let u (r : Bool) := c r • f r
  have hn (r : Bool) : ‖u r‖ ^ 2 = ‖a r‖ ^ 2 := by cases r <;> assumption
  have hf : ‖f false‖ = 1 := by
    have h : ‖f false‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum,
        Complex.ofReal_re, Complex.one_re] using congrArg Complex.re (hv false)
    nlinarith [norm_nonneg (f false)]
  obtain ⟨t, ht⟩ : ∃ t : Bool, ‖u (!t)‖ ^ 2 ≤ ‖u t‖ ^ 2 := by
    rcases le_total (‖u false‖ ^ 2) (‖u true‖ ^ 2) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hsym : ⟪u t, u (!t)⟫_ℂ = ⟪u (!t), u t⟫_ℂ := by
    cases t
    · exact hs
    · exact hs.symm
  have hb : ‖u t + u (!t)‖ * ‖u t - u (!t)‖ = bias a v := by
    cases t
    · exact he
    · rw [add_comm, norm_sub_rev]
      exact he
  obtain ⟨w, hw, h⟩ := ray_advantage _ _ _ hf hsym ht
  have hw' : ∑ z, conj (w z) * w z = 1 := by
    rw [← inner_coords, inner_self_eq_norm_sq_to_K, hw]
    simp
  have hp (r : Bool) : ‖⟪w, u r⟫_ℂ‖ ^ 2 = ‖a r‖ ^ 2 * prob w.ofLp (v r) := by
    rw [show u r = c r • f r from rfl, inner_smul_right, norm_mul, mul_pow, hc,
      inner_coords]
    rfl
  rw [hp, hp, hb, hn, hn] at h
  have hm := miss_hit w.ofLp hw' t v hv
  have ho := miss_other w.ofLp t v
  refine ⟨w.ofLp, t, hw', ?_⟩
  cases t <;> simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at h hm ho ⊢ <;>
    rw [hm, ho] <;> linarith only [h, prob_sum a ha]

end TDCSG.Physics.MarkerOptimum
